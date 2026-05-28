// See LICENSE for license details.

package replay
package passes

import firrtl._
import firrtl.ir._

import replay.core.ChainType

import mdf.macrolib.SRAMMacro

import java.io.{File, FileWriter}

class DumpChainsJson(
  dir: File,
  top: String,
  meta: ReplayMetaData,
  srams: Map[String, SRAMMacro],
)(implicit val param: org.chipsalliance.cde.config.Parameters)
    extends firrtl.passes.Pass {

  override def name = "[replay] Dump Daisy Chains JSON"

  private case class ChainRecord(
    chain_type_id: Int,
    hierarchical_state_path_or_null: Option[String],
    width: Int,
    depth: Int,
    module: String,
    chain_type: String,
    firrtl_path: Option[String],
  )

  private def humanChainType(t: ChainType.Value): String = t match {
    case ChainType.Trace   => "Trace"
    case ChainType.Regs    => "Reg"
    case ChainType.SRAM    => "SRAM"
    case ChainType.RegFile => "RegFile"
    case ChainType.Cntr    => "Counter"
  }

  private def addPad(recs: collection.mutable.ArrayBuffer[ChainRecord], cw: Int, dw: Int, module: String)(
    chainType: ChainType.Value
  ): Unit = {
    (cw - dw) match {
      case 0 =>
      case pad =>
        recs += ChainRecord(
          chain_type_id = chainType.id,
          hierarchical_state_path_or_null = None,
          width = pad,
          depth = -1,
          module = module,
          chain_type = humanChainType(chainType),
          firrtl_path = None,
        )
    }
  }

  private def escape(s: String): String =
    s.flatMap {
      case '"'  => "\\\""
      case '\\' => "\\\\"
      case '\n' => "\\n"
      case '\r' => "\\r"
      case '\t' => "\\t"
      case c    => c.toString
    }

  private def recToJson(r: ChainRecord): String = {
    val pathValue = r.hierarchical_state_path_or_null.map(s => s"\"${escape(s)}\"").getOrElse("null")
    val firrtlValue = r.firrtl_path.map(s => s"\"${escape(s)}\"").getOrElse("null")
    s"""{"chain_type_id":${r.chain_type_id},"hierarchical_state_path_or_null":${pathValue},"width":${r.width},"depth":${r.depth},"module":"${escape(r.module)}","chain_type":"${escape(r.chain_type)}","firrtl_path":${firrtlValue}}"""
  }

  private def collectRecords(
    recs: collection.mutable.ArrayBuffer[ChainRecord],
    mod: String,
    path: String,
  )(chainType: ChainType.Value)(implicit daisyWidth: Int): Unit = {
    meta.chains(chainType).get(mod) match {
      case Some(chain) if chain.nonEmpty =>
        val chainId = chainType.id
        val (cw, dw) = (chain.foldLeft((0, 0))) { case ((chainWidth, dataWidth), s) =>
          val dwAdd = s match {
            case i: DefInstance =>
              val sram = srams(i.module)
              chainType match {
                case ChainType.SRAM =>
                  recs += ChainRecord(
                    chain_type_id = chainId,
                    hierarchical_state_path_or_null = Some(s"${path}.${i.name}.ram"),
                    width = sram.width,
                    depth = sram.depth.toInt,
                    module = mod,
                    chain_type = humanChainType(chainType),
                    firrtl_path = Some(s"~${top}|${mod}>${i.name}.ram"),
                  )
                  sram.width
                case ChainType.Trace =>
                  val ports = sram.ports.filter(_.output.nonEmpty)
                  ports.foldLeft(0) { (sum, p) =>
                    val width = p.width.getOrElse(0)
                    recs += ChainRecord(
                      chain_type_id = chainId,
                      hierarchical_state_path_or_null = Some(s"${path}.${i.name}.${p.output.get.name}"),
                      width = width,
                      depth = -1,
                      module = mod,
                      chain_type = humanChainType(chainType),
                      firrtl_path = Some(s"~${top}|${mod}>${i.name}.${p.output.get.name}"),
                    )
                    sum + width
                  }
                case _ => 0
              }

            case m: DefMemory if m.readLatency > 0 =>
              val width = bitWidth(m.dataType).toInt
              chainType match {
                case ChainType.SRAM =>
                  recs += ChainRecord(
                    chain_type_id = chainId,
                    hierarchical_state_path_or_null = Some(s"${path}.${m.name}"),
                    width = width,
                    depth = m.depth.toInt,
                    module = mod,
                    chain_type = humanChainType(chainType),
                    firrtl_path = Some(s"~${top}|${mod}>${m.name}"),
                  )
                  width
                case ChainType.Trace =>
                  m.readers.foreach { r =>
                    recs += ChainRecord(
                      chain_type_id = chainId,
                      hierarchical_state_path_or_null = Some(s"${path}.${m.name}_${r}_data"),
                      width = width,
                      depth = -1,
                      module = mod,
                      chain_type = humanChainType(chainType),
                      firrtl_path = Some(s"~${top}|${mod}>${m.name}_${r}_data"),
                    )
                  }
                  m.readwriters.foreach { rw =>
                    recs += ChainRecord(
                      chain_type_id = chainId,
                      hierarchical_state_path_or_null = Some(s"${path}.${m.name}_${rw}_rdata"),
                      width = width,
                      depth = -1,
                      module = mod,
                      chain_type = humanChainType(chainType),
                      firrtl_path = Some(s"~${top}|${mod}>${m.name}_${rw}_rdata"),
                    )
                  }
                  (m.readers.size + m.readwriters.size) * width
                case _ => 0
              }

            case m: DefMemory =>
              val name = m.name
              val width = bitWidth(m.dataType).toInt
              chainType match {
                case ChainType.RegFile =>
                  recs += ChainRecord(
                    chain_type_id = chainId,
                    hierarchical_state_path_or_null = Some(s"${path}.${name}"),
                    width = width,
                    depth = m.depth.toInt,
                    module = mod,
                    chain_type = humanChainType(chainType),
                    firrtl_path = Some(s"~${top}|${mod}>${m.name}"),
                  )
                  width
                case ChainType.Regs =>
                  (0 until m.depth.toInt).foldLeft(0) { (sum, i) =>
                    recs += ChainRecord(
                      chain_type_id = chainId,
                      hierarchical_state_path_or_null = Some(s"${path}.${name}[${i}]"),
                      width = width,
                      depth = -1,
                      module = mod,
                      chain_type = humanChainType(chainType),
                      firrtl_path = Some(s"~${top}|${mod}>${m.name}[${i}]"),
                    )
                    sum + width
                  }
                case _ => 0
              }

            case r: DefRegister =>
              val name = r.name
              val width = bitWidth(r.tpe).toInt
              recs += ChainRecord(
                chain_type_id = chainId,
                hierarchical_state_path_or_null = Some(s"${path}.${name}"),
                width = width,
                depth = -1,
                module = mod,
                chain_type = humanChainType(chainType),
                firrtl_path = Some(s"~${top}|${mod}>${r.name}"),
              )
              width

            case _ => 0
          }
          val newDw = dataWidth + dwAdd
          val newCw = Stream.from(0).map(chainWidth + _ * daisyWidth).dropWhile(_ < newDw).head
          (newCw, newDw)
        }
        addPad(recs, cw, dw, mod)(chainType)
      case _ =>
    }

    meta.childInsts(mod).foreach { child =>
      collectRecords(recs, meta.instModMap((child, mod)), s"${path}.${child}")(chainType)
    }
  }

  def run(c: Circuit): Circuit = {
    implicit val daisyWidth: Int = param(core.DaisyWidth)
    val records = collection.mutable.ArrayBuffer[ChainRecord]()
    ChainType.values.toList.foreach(collectRecords(records, c.main, c.main))

    val out = new File(dir, s"${c.main}.replay.chain.json")
    val fw = new FileWriter(out)
    try {
      fw.write("[\n")
      fw.write(records.map(recToJson).mkString(",\n"))
      fw.write("\n]\n")
    } finally {
      fw.close()
    }
    c
  }
}
