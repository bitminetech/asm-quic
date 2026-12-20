import Expected.QuicRangesRemoveARM64Trace
import Expected.QuicStreamOutRemoveCall
import Expected.QuicStreamOutARM64Platform

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline (Region)
open Quic.StreamOut.Registered

abbrev RemoveLog := List RangesRemove.ARM64.Event

structure RemoveImage {os : OS} (a : Invocation os) : Prop where
  text : RemoveText os.profile a.b
  image : RangesRemove.ARM64.HasImage (a.b.child .remove) a.initial.mem

def removeChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  let base := a.b.child .remove
  withRemove rest (fun s t => RangesRemove.ARM64.Traced base (RangesRemove.ARM64.callTrace base s) s t)
    fun s t (es : RemoveLog) =>
      RangesRemove.ARM64.CallEntry base s ∧ es = RangesRemove.ARM64.callTrace base s ∧
      RangesRemove.ARM64.Traced base es s t

end Quic.StreamOut.ARM64
