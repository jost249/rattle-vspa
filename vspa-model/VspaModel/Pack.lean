/-
Toolchain layer T2: bundle legality, the in-order packetizer with its soundness theorem, the
pipeline dependences as packetizer edges, and the re-packing measurement (docs/PACK.md).
-/
import VspaModel.Pack.Legal
import VspaModel.Pack.Slots
import VspaModel.Pack.Sched
import VspaModel.Pack.Deps
import VspaModel.Pack.Visibility
import VspaModel.Pack.Api
import VspaModel.Pack.Measure
import VspaModel.Pack.Timed
import VspaModel.Pack.ScalarSound
import VspaModel.Pack.ScalarSim
import VspaModel.Pack.PackedRun
import VspaModel.Pack.DepsCheck
import VspaModel.Pack.RagSound
import VspaModel.Pack.MeasureSound
import VspaModel.Pack.BlockEnd
import VspaModel.Pack.BlockRun
import VspaModel.Pack.Settled
import VspaModel.Pack.Reorder
import VspaModel.Pack.BlockCheck
