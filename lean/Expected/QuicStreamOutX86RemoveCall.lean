import Expected.QuicRangesRemoveX86Trace
import Expected.QuicStreamOutRemoveCall
import Expected.QuicStreamOutX86Platform

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline (Region)
open Quic.StreamOut.Registered

abbrev RemoveLog := List RangesRemove.X86_64.Event

structure RemoveImage {os : OS} (a : Invocation os) : Prop where
  text : RemoveText os.profile a.b
  executable : ∀ v, (removeCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : RangesRemove.X86_64.HasImage (a.b.child .remove) a.initial.mem

def removeChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  let base := a.b.child .remove
  withRemove rest (fun s t => RangesRemove.X86_64.Traced base (RangesRemove.X86_64.callTrace base s) s t)
    fun s t (es : RemoveLog) =>
      RangesRemove.X86_64.CallEntry base s ∧ es = RangesRemove.X86_64.callTrace base s ∧
      RangesRemove.X86_64.Traced base es s t

end Quic.StreamOut.X86_64
