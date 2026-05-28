// See LICENSE for license details.

package replay
package passes

import firrtl._
import firrtl.ir._
import firrtl.Mappers._
import firrtl.Utils._
import firrtl.passes.MemPortUtils._
import WrappedExpression.weq
import circt.stage.ChiselStage

import midas.passes.Utils.cat
import replay.core._

import java.io.StringWriter

import mdf.macrolib.SRAMMacro
import org.chipsalliance.cde.config.Parameters

class AddDaisyChains(
  meta: ReplayMetaData,
  srams: Map[String, SRAMMacro],
)(implicit val param: Parameters)
    extends firrtl.passes.Pass {
  override def name = "[replay] Add Daisy Chains"

  private type DefModules = collection.mutable.ArrayBuffer[DefModule]
  private type Statements = collection.mutable.ArrayBuffer[Statement]
  private type Readers = collection.mutable.HashMap[String, Seq[String]]
  private type Netlist = collection.mutable.HashMap[String, Expression]
  private type ChainModSet = collection.mutable.HashSet[String]

  private def wref(s: String, t: Type = UnknownType, k: Kind = ExpKind) = WRef(s, t, k, UnknownFlow)
  private def wsub(e: Expression, s: String) = WSubField(e, s, UnknownType, UnknownFlow)
  private def widx(e: Expression, i: Int) = WSubIndex(e, i, UnknownType, UnknownFlow)
  private def bits(e: Expression, high: BigInt, low: BigInt) =
    DoPrim(PrimOps.Bits, Seq(e), Seq(high, low), UnknownType)
  private def one = UIntLiteral(1, IntWidth(1))
  private def boolNot(e: Expression) = DoPrim(PrimOps.Not, Seq(e), Nil, BoolType)
  private def boolAnd(a: Expression, b: Expression) = DoPrim(PrimOps.And, Seq(a, b), Nil, BoolType)

  private def boolType: Type = firrtl.Utils.BoolType

  private def uintType(width: Int): Type = UIntType(IntWidth(width))

  private def decoupledType(payloadType: Type): Type =
    BundleType(
      Seq(
        Field("ready", Default, boolType),
        Field("valid", Default, boolType),
        Field("bits", Default, payloadType),
      )
    )

  private def daisyType(implicit p: Parameters): Type = {
    val daisyWidth = p(core.DaisyWidth)
    val sramChainNum = p(core.SRAMChainNum)
    val dataType = decoupledType(uintType(daisyWidth))
    BundleType(
      Seq(
        Field("trace", Default, VectorType(decoupledType(uintType(daisyWidth)), 1)),
        Field("regs", Default, VectorType(decoupledType(uintType(daisyWidth)), 1)),
        Field("sram", Default, VectorType(BundleType(Seq(Field("in", Default, dataType), Field("out", Default, dataType), Field("restart", Default, boolType))), sramChainNum)),
        Field("regfile", Default, VectorType(BundleType(Seq(Field("in", Default, dataType), Field("out", Default, dataType), Field("restart", Default, boolType))), 1)),
        Field("cntr", Default, VectorType(decoupledType(uintType(daisyWidth)), 1)),
      )
    )
  }

  private def inv(p: mdf.macrolib.PortPolarity) = p match {
    case mdf.macrolib.ActiveHigh | mdf.macrolib.PositiveEdge => false
    case mdf.macrolib.ActiveLow | mdf.macrolib.NegativeEdge  => true
  }

  private def renameCircuit(circuit: Circuit, namespace: Namespace): Circuit = {
    val moduleRenameMap = collection.mutable.HashMap[String, String]()
    circuit.modules.foreach { m =>
      moduleRenameMap(m.name) = namespace.newName(m.name)
    }

    def renameExp(e: Expression): Expression = e.map(renameExp) match {
      case e: WSubField => e
      case e: WSubIndex => e
      case e: WSubAccess => e
      case e: WRef if e.kind == InstanceKind =>
        e.copy(tpe = e.tpe) // keep instance type, module type is renamed at definition site
      case other => other
    }

    def renameStmt(s: Statement): Statement = s.map(renameStmt).map(renameExp) match {
      case i: DefInstance => i.copy(module = moduleRenameMap(i.module))
      case other           => other
    }

    val renamedMods = circuit.modules.map {
      case m: Module =>
        m.copy(name = moduleRenameMap(m.name), body = renameStmt(m.body))
      case m: ExtModule =>
        m.copy(name = moduleRenameMap(m.name))
    }
    circuit.copy(modules = renamedMods, main = moduleRenameMap(circuit.main))
  }

  private def generateChain(
    chainGen: () => chisel3.Module,
    namespace: Namespace,
    chainMods: DefModules,
    instIdx: Int = 0,
  )(implicit chainType: ChainType.Value): Seq[Statement] = {
    val chirrtl = Parser.parse(ChiselStage.emitCHIRRTL(chainGen()))
    val compiled = (new MiddleFirrtlCompiler).compile(CircuitState(chirrtl, ChirrtlForm), new StringWriter).circuit
    val circuit = renameCircuit(compiled, namespace)
    chainMods ++= circuit.modules
    Seq(
      DefInstance(NoInfo, chainRef(instIdx).name, circuit.main, UnknownType),
      IsInvalid(NoInfo, chainRef(instIdx)),
    )
  }

  private def chainRef(i: Int = 0)(implicit chainType: ChainType.Value) =
    wref(s"${chainType.toString.toLowerCase}_$i", UnknownType, InstanceKind)

  private def chainIo(i: Int = 0)(implicit chainType: ChainType.Value) =
    wsub(chainRef(i), "io")

  private def chainDataIo(pin: String, i: Int = 0)(implicit chainType: ChainType.Value) =
    wsub(wsub(chainIo(i), "dataIo"), pin)

  private def daisyPort(pin: String, idx: Int = 0)(implicit chainType: ChainType.Value) =
    wsub(widx(wsub(wref("daisy"), s"${chainType.toString.toLowerCase}"), idx), pin)

  private def childDaisyPort(child: String)(pin: String, idx: Int = 0)(implicit chainType: ChainType.Value) =
    wsub(widx(wsub(wsub(wref(child), "daisy"), s"${chainType.toString.toLowerCase}"), idx), pin)

  private def bigRegFile(s: DefMemory) =
    s.readLatency == 0 && s.depth >= 32 && bitWidth(s.dataType) >= 32

  private def collect(chainType: ChainType.Value, chains: Statements)(s: Statement): Statement = {
    chainType match {
      case ChainType.Trace =>
        s match {
          case i: DefInstance if srams.contains(i.module) => chains += i
          case m: DefMemory if m.readLatency == 1          => chains += m
          case _                                            =>
        }
      case ChainType.Regs =>
        s match {
          case r: DefRegister                                 => chains += r
          case m: DefMemory if m.readLatency == 0 && !bigRegFile(m) => chains += m
          case _                                              =>
        }
      case ChainType.RegFile =>
        s match {
          case m: DefMemory if bigRegFile(m) => chains += m
          case _                              =>
        }
      case ChainType.SRAM =>
        s match {
          case i: DefInstance if srams.contains(i.module) => chains += i
          case m: DefMemory if m.readLatency == 1          => chains += m
          case m: DefMemory if m.readLatency > 0           => error(s"${m.info}: unsupported memory type")
          case _                                            =>
        }
      case ChainType.Cntr =>
    }
    s.map(collect(chainType, chains))
  }

  private def buildNetlist(netlist: Netlist)(s: Statement): Statement = {
    s match {
      case c: Connect => netlist(c.loc.serialize) = c.expr
      case n: DefNode => netlist(n.name) = n.value
      case _          =>
    }
    s.map(buildNetlist(netlist))
  }

  private def insertRegChains(
    m: Module,
    namespace: Namespace,
    netlist: Netlist,
    readers: Readers,
    chainMods: DefModules,
    hasChain: ChainModSet,
  )(implicit chainType: ChainType.Value): Seq[Statement] = {
    def sumWidths(stmts: Statements): Int = (stmts foldLeft 0) {
      case (sum, s: DefRegister) =>
        sum + bitWidth(s.tpe).toInt
      case (sum, s: DefMemory) if s.readLatency == 0 && !bigRegFile(s) =>
        sum + bitWidth(s.dataType).toInt * s.depth.toInt
      case (sum, s: DefMemory) if s.readLatency == 1 =>
        sum + bitWidth(s.dataType).toInt * (s.readers.size + s.readwriters.size)
      case (sum, s: DefInstance) =>
        val sram = srams(s.module)
        sum + sram.width * sram.ports.count(_.output.nonEmpty)
    }

    def daisyConnects(regs: Seq[Expression], daisyLen: Int, daisyWidth: Int): Seq[Connect] = {
      ((0 until daisyLen).foldRight((Seq[Connect](), 0, 0))) { case (i, (stmts, index, offset)) =>
        def loop(total: Int, index: Int, offset: Int, wires: Seq[Expression]): (Int, Int, Seq[Expression]) = {
          (daisyWidth - total) match {
            case 0 => (index, offset, wires)
            case margin if index < regs.size =>
              val reg = regs(index)
              val width = bitWidth(reg.tpe).toInt - offset
              if (width <= margin) {
                loop(total + width, index + 1, 0, wires :+ bits(reg, width - 1, 0))
              } else {
                loop(total + margin, index, offset + margin, wires :+ bits(reg, width - 1, width - margin))
              }
            case margin =>
              loop(total + margin, index, offset, wires :+ UIntLiteral(0, IntWidth(margin)))
          }
        }
        val (idx, off, wires) = loop(0, index, offset, Nil)
        (stmts :+ Connect(NoInfo, widx(chainDataIo("data"), i), cat(wires)), idx, off)
      }._1
    }

    val chainElems = new Statements
    collect(chainType, chainElems)(m.body)
    meta.chains(chainType)(m.name) = chainElems
    if (chainElems.isEmpty) {
      Nil
    } else {
      lazy val chain = new RegChain()(param.alterPartial({
        case DataWidth => sumWidths(chainElems)
      }))
      val instStmts = generateChain(() => chain, namespace, chainMods)
      val clock = m.ports.flatMap(p => create_exps(wref(p.name, p.tpe))).find(_.tpe == ClockType)
      val portConnects = Seq(
        Connect(NoInfo, wsub(chainRef(), "clock"), clock.get),
        Connect(NoInfo, wsub(chainRef(), "reset"), wref("daisyReset")),
        Connect(NoInfo, wsub(chainIo(), "stall"), not(wref("targetFire"))),
        Connect(NoInfo, daisyPort("out"), chainDataIo("out")),
      )
      hasChain += m.name
      val stmts = new Statements
      val regs: Seq[Expression] = meta.chains(chainType)(m.name).toSeq.flatMap {
        case s: DefRegister => create_exps(s.name, s.tpe)
        case s: DefMemory =>
          chainType match {
            case ChainType.Regs =>
              val rs = (0 until s.depth.toInt).map(i => s"scan_$i")
              val mem = s.copy(readers = s.readers ++ rs)
              val exps = rs.map(r => create_exps(memPortField(mem, r, "data")))
              readers(s.name) = rs
              (0 until exps.head.size).foldLeft(Seq[Expression]())((res, i) => res ++ exps.map(_(i)))
            case ChainType.Trace =>
              s.readers.flatMap(r => create_exps(memPortField(s, r, "data")).reverse) ++
                s.readwriters.flatMap(rw => create_exps(memPortField(s, rw, "rdata")).reverse)
            case _ => Seq.empty
          }
        case s: DefInstance =>
          val memref = wref(s.name, s.tpe, InstanceKind)
          val ports = srams(s.module).ports.filter(_.output.nonEmpty)
          ports.map(p => wsub(memref, p.output.get.name))
      }
      stmts ++= instStmts
      stmts ++= portConnects
      stmts ++= daisyConnects(regs, chain.daisyLen, chain.daisyWidth)
      stmts.toSeq
    }
  }

  private def insertSRAMChains(
    m: Module,
    namespace: Namespace,
    netlist: Netlist,
    repl: Netlist,
    chainMods: DefModules,
    hasChain: ChainModSet,
  )(implicit chainType: ChainType.Value): Seq[Statement] = {
    def sumWidths(stmts: Statements): (Int, Int, Int) = (stmts foldLeft (0, 0, 0)) {
      case ((sum, max, depth), s: DefMemory) =>
        val width = bitWidth(s.dataType).toInt
        (sum + width, max max width, depth max s.depth.toInt)
      case ((sum, max, depth), s: DefInstance) =>
        val sram = srams(s.module)
        (sum + sram.width, max max sram.width, depth max sram.depth.toInt)
    }

    def daisyConnect(stmts: Statements)(elem: (Statement, Int)): Expression = {
      type PortGuard = (Option[Expression], Boolean)
      val (data, addr, ce, re): (Expression, Expression, PortGuard, PortGuard) = (elem._1: @unchecked) match {
        case s: DefInstance =>
          val memref = wref(s.name, s.tpe, InstanceKind)
          val port = srams(s.module).ports.filter(_.output.nonEmpty).head
          (
            wsub(memref, port.output.get.name),
            wsub(memref, port.address.name),
            port.chipEnable.map(ce => Some(wsub(memref, ce.name)) -> inv(ce.polarity)).getOrElse(None -> false),
            port.readEnable.map(re => Some(wsub(memref, re.name)) -> inv(re.polarity)).getOrElse(None -> false),
          )
        case s: DefMemory if s.readers.nonEmpty =>
          (
            memPortField(s, s.readers.head, "data"),
            memPortField(s, s.readers.head, "addr"),
            Some(memPortField(s, s.readers.head, "en")) -> false,
            None -> false,
          )
        case s: DefMemory =>
          (
            memPortField(s, s.readwriters.head, "rdata"),
            memPortField(s, s.readwriters.head, "addr"),
            Some(memPortField(s, s.readwriters.head, "en")) -> false,
            Some(not(memPortField(s, s.readwriters.head, "wmode"))) -> false,
          )
      }

      def guardExpr(guard: PortGuard): Option[Expression] = guard._1.map { expr =>
        val resolved = netlist.getOrElse(expr.serialize, expr)
        if (guard._2) boolNot(resolved) else resolved
      }

      def combineGuards(left: Option[Expression], right: Option[Expression]): Expression = (left, right) match {
        case (Some(l), Some(r)) => and(l, r)
        case (Some(l), None)    => l
        case (None, Some(r))    => r
        case (None, None)       => UIntLiteral(1, IntWidth(1))
      }

      val addrIn = wsub(widx(wsub(chainIo(), "addrIo"), elem._2), "in")
      val addrOut = wsub(widx(wsub(chainIo(), "addrIo"), elem._2), "out")

      def memPortConnects(s: Statement): Statement = {
        s match {
          case Connect(_, loc, expr) =>
            kind(loc) match {
              case MemKind | InstanceKind if weq(loc, addr) =>
                repl(loc.serialize) = Mux(wsub(addrOut, "valid"), wsub(addrOut, "bits"), expr, UnknownType)
              case _ =>
            }
          case _ =>
        }
        s.map(memPortConnects)
      }

      if (chainType == ChainType.SRAM) {
        memPortConnects(m.body)
        stmts ++= Seq(
          Connect(NoInfo, wsub(addrIn, "bits"), netlist.getOrElse(addr.serialize, addr)),
          Connect(
            NoInfo,
            wsub(addrIn, "valid"),
            combineGuards(guardExpr(ce), guardExpr(re)),
          ),
        )
      }
      cat(create_exps(data).reverse)
    }

    def daisyConnects(elems: Statements, width: Int, daisyLen: Int, daisyWidth: Int): Seq[Statement] = {
      if (netlist.isEmpty) buildNetlist(netlist)(m.body)
      val stmts = new Statements
      val dataCat = cat(elems.zipWithIndex.toSeq.map(daisyConnect(stmts)))
      val dataConnects = {
        (0 until daisyLen).foldRight((Seq[Connect](), width - 1)) { case (i, (out, high)) =>
          val low = (high - daisyWidth + 1) max 0
          val input = bits(dataCat, high, low)
          val conn = (daisyWidth - (high - low + 1)) match {
            case 0 => Connect(NoInfo, widx(chainDataIo("data"), i), input)
            case margin =>
              val pad = UIntLiteral(0, IntWidth(margin))
              Connect(NoInfo, widx(chainDataIo("data"), i), cat(Seq(input, pad)))
          }
          (out :+ conn, high - daisyWidth)
        }._1
      }
      dataConnects ++ stmts
    }

    val chainElems = new Statements
    collect(chainType, chainElems)(m.body)
    meta.chains(chainType)(m.name) = chainElems
    if (chainElems.isEmpty) {
      Nil
    } else {
      val (sum, max, depth) = sumWidths(chainElems)
      lazy val chain = new SRAMChain()(param.alterPartial({
        case DataWidth => sum
        case MemWidth  => max
        case MemDepth  => depth
        case MemNum    => chainElems.size
        case SeqRead   => chainType == ChainType.SRAM
      }))
      val instStmts = generateChain(() => chain, namespace, chainMods)
      val clock = m.ports.flatMap(p => create_exps(wref(p.name, p.tpe))).find(_.tpe == ClockType)
      val portConnects = Seq(
        Connect(NoInfo, wsub(chainRef(), "clock"), clock.get),
        Connect(NoInfo, wsub(chainRef(), "reset"), wref("daisyReset")),
        Connect(NoInfo, wsub(chainIo(), "stall"), not(wref("targetFire"))),
        Connect(NoInfo, wsub(chainIo(), "restart"), daisyPort("restart")),
        Connect(NoInfo, daisyPort("out"), chainDataIo("out")),
      )
      hasChain += m.name
      instStmts ++ portConnects ++ daisyConnects(chainElems, sum, chain.daisyLen, chain.daisyWidth)
    }
  }

  private def insertChains(
    m: Module,
    namespace: Namespace,
    netlist: Netlist,
    readers: Readers,
    repl: Netlist,
    chainMods: DefModules,
    hasChainMap: Map[ChainType.Value, ChainModSet],
  )(t: ChainType.Value): Statement = {
    implicit val chainType: ChainType.Value = t
    val hasChain = hasChainMap(chainType)
    val chainStmts = chainType match {
      case ChainType.Trace | ChainType.Regs | ChainType.Cntr =>
        insertRegChains(m, namespace, netlist, readers, chainMods, hasChain)
      case ChainType.SRAM | ChainType.RegFile =>
        insertSRAMChains(m, namespace, netlist, repl, chainMods, hasChain)
    }

    val chainNum = 1
    val childrenWithChains = meta.childInsts(m.name).filter(x => hasChain(meta.instModMap((x, m.name))))
    val invalids = childrenWithChains.flatMap(c => Seq(IsInvalid(NoInfo, childDaisyPort(c)("in")), IsInvalid(NoInfo, childDaisyPort(c)("out"))))

    val connects = (childrenWithChains.foldLeft((None: Option[String], Seq[Connect]()))) {
      case ((None, stmts), child) if !hasChain(m.name) =>
        (Some(child), stmts :+ Connect(NoInfo, daisyPort("out"), childDaisyPort(child)("out")))
      case ((None, stmts), child) =>
        (Some(child), stmts :+ Connect(NoInfo, chainDataIo("in", chainNum - 1), childDaisyPort(child)("out")))
      case ((Some(p), stmts), child) =>
        (Some(child), stmts :+ Connect(NoInfo, childDaisyPort(p)("in"), childDaisyPort(child)("out")))
    } match {
      case (None, stmts) if !hasChain(m.name) => stmts
      case (None, stmts)                      => stmts :+ Connect(NoInfo, chainDataIo("in", chainNum - 1), daisyPort("in"))
      case (Some(p), stmts)                   => stmts :+ Connect(NoInfo, childDaisyPort(p)("in"), daisyPort("in"))
    }

    if (childrenWithChains.nonEmpty) hasChain += m.name
    Block((invalids ++ chainStmts ++ connects).toSeq)
  }

  private def updateStmts(
    readers: Readers,
    repl: Netlist,
    clock: Option[Expression],
    stmts: Statements,
  )(s: Statement): Statement = s match {
    case i: DefInstance if !srams.contains(i.module) =>
      Block(
        Seq(
          i,
          Connect(NoInfo, childDaisyPort(i.name)("restart")(ChainType.SRAM), daisyPort("restart")(ChainType.SRAM)),
          Connect(NoInfo, childDaisyPort(i.name)("restart")(ChainType.RegFile), daisyPort("restart")(ChainType.RegFile)),
        )
      )
    case s: DefMemory =>
      readers.get(s.name) match {
        case None => s
        case Some(rs) =>
          val mem = s.copy(readers = s.readers ++ rs)
          Block(mem +: rs.zipWithIndex.flatMap { case (r, i) =>
            val addr = UIntLiteral(i, IntWidth(chisel3.util.log2Ceil(s.depth) max 1))
            Seq(
              Connect(NoInfo, memPortField(mem, r, "clk"), clock.get),
              Connect(NoInfo, memPortField(mem, r, "en"), one),
              Connect(NoInfo, memPortField(mem, r, "addr"), addr),
            )
          })
      }
    case c: Connect =>
      kind(c.loc) match {
        case MemKind | InstanceKind =>
          repl.get(c.loc.serialize) match {
            case Some(expr) =>
              stmts += c.copy(expr = expr)
              EmptyStmt
            case None => c
          }
        case _ => c
      }
    case other => other.map(updateStmts(readers, repl, clock, stmts))
  }

  private def transform(
    namespace: Namespace,
    daisyType: Type,
    chainMods: DefModules,
    hasChain: Map[ChainType.Value, ChainModSet],
  )(m: DefModule): DefModule = m match {
    case m: Module if !srams.contains(m.name) =>
      val netlist = new Netlist
      val readers = new Readers
      val stmts = new Statements
      val repl = new Netlist
      val clock = m.ports.flatMap(p => create_exps(wref(p.name, p.tpe))).find(_.tpe == ClockType)
      val daisyPortDecl = Port(NoInfo, "daisy", Output, daisyType)
      val daisyInvalid = IsInvalid(NoInfo, wref("daisy", daisyType))
      val chainStmts = ChainType.values.toList.map(insertChains(m, namespace, netlist, readers, repl, chainMods, hasChain))
      val bodyx = updateStmts(readers, repl, clock, stmts)(m.body)
      m.copy(ports = m.ports :+ daisyPortDecl, body = Block(Seq(daisyInvalid, bodyx) ++ chainStmts ++ stmts))
    case other => other
  }

  def run(c: Circuit): Circuit = {
    val namespace = Namespace(c)
    val chainMods = new DefModules
    val hasChain = ChainType.values.toList.map(_ -> new ChainModSet).toMap
    val targetMods = postorder(c, meta)(transform(namespace, daisyType, chainMods, hasChain))
    c.copy(modules = (chainMods ++ targetMods).toSeq)
  }
}
