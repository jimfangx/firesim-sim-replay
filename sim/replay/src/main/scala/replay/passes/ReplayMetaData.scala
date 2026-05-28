// See LICENSE for license details.

package replay
package passes

import firrtl.ir._
import firrtl.Mappers._

import scala.collection.mutable.{ArrayBuffer, HashMap, HashSet, LinkedHashSet}
import replay.core.ChainType

object ReplayMetaData {
  private def collectChildren(
    mname: String,
    meta: ReplayMetaData,
    blackboxes: Set[String],
  )(s: Statement): Statement = {
    s match {
      case s: DefInstance if !blackboxes(s.module) =>
        meta.childMods(mname) += s.module
        meta.childInsts(mname) += s.name
        meta.instModMap((s.name, mname)) = s.module
      case _ =>
    }
    s.map(collectChildren(mname, meta, blackboxes))
  }

  private def collectChildrenMod(
    meta: ReplayMetaData,
    blackboxes: Set[String],
  )(m: DefModule): DefModule = {
    meta.childInsts(m.name) = ArrayBuffer[String]()
    meta.childMods(m.name) = LinkedHashSet[String]()
    m.map(collectChildren(m.name, meta, blackboxes))
  }

  def apply(c: Circuit): ReplayMetaData = {
    val meta = new ReplayMetaData
    val blackboxes = c.modules.collect { case m: ExtModule => m.name }.toSet
    c.modules.map(collectChildrenMod(meta, blackboxes))
    meta
  }
}

class ReplayMetaData {
  type ChainMap = HashMap[String, ArrayBuffer[Statement]]
  type ChildMods = HashMap[String, LinkedHashSet[String]]
  type ChildInsts = HashMap[String, ArrayBuffer[String]]
  type InstModMap = HashMap[(String, String), String]

  val childMods = new ChildMods
  val childInsts = new ChildInsts
  val instModMap = new InstModMap
  val chains = (ChainType.values.toList.map(_ -> new ChainMap)).toMap
}

object postorder {
  def apply(c: Circuit, meta: ReplayMetaData)(visit: DefModule => DefModule): Seq[DefModule] = {
    val head = c.modules.find(_.name == c.main).get
    val visited = HashSet[String]()
    def loop(m: DefModule): Seq[DefModule] = {
      val res = c.modules.filter(x => meta.childMods(m.name)(x.name)).flatMap(loop)
      if (visited(m.name)) {
        res
      } else {
        visited += m.name
        res :+ visit(m)
      }
    }
    loop(head) ++ c.modules.collect { case m: ExtModule => m }
  }
}
