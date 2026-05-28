// See LICENSE for license details.

package replay
package passes

import firrtl._
import firrtl.annotations.NoTargetAnnotation
import firrtl.options.TargetDirAnnotation
import firrtl.stage.TransformManager.TransformDependency
import firrtl.stage.Forms

import java.io.File

import mdf.macrolib.SRAMMacro
import org.chipsalliance.cde.config.Parameters

/** Inserts hierarchical replay daisy chains and emits per-element chain metadata as JSON. */
class ReplayTransform extends Transform {
  override def inputForm: CircuitForm = LowForm
  override def outputForm: CircuitForm = LowForm
  override def prerequisites: Seq[TransformDependency] = Forms.LowForm
  override def invalidates(a: Transform): Boolean = false

  private case class ReplayOutputDir(dir: File) extends NoTargetAnnotation

  private def outputDir(state: CircuitState): File = {
    val td = state.annotations.collectFirst { case TargetDirAnnotation(value) => new File(value) }
    td.getOrElse(new File("."))
  }

  def execute(state: CircuitState): CircuitState = {
    implicit val param: Parameters =
      state.annotations.collectFirst { case midas.stage.phases.ConfigParametersAnnotation(p) => p }.get

    val srams = Map.empty[String, SRAMMacro]
    val meta = ReplayMetaData(state.circuit)
    val outDir = outputDir(state)

    val xforms: Seq[Transform] = Seq(
      new AddDaisyChains(meta, srams),
      new DumpChainsJson(outDir, state.circuit.main, meta, srams),
    )

    xforms.foldLeft(state) { (in, xform) =>
      xform.runTransform(in)
    }.copy(form = outputForm)
  }
}
