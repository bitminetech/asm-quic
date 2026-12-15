import Proofs.QuicOnCloseARM64Entry
import Expected.QuicOnCloseARM64World
import Proofs.QuicOnCloseValues

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)



theorem inputs (n : Node c.d) (h : Back c t es) (yes : c.d.active) :
    Arguments c.d (launchClose c t).mem.read64 := by
  have kept := (passed c h yes).kept
  refine arguments c.loans n yes c.values (fun x ok => kept.read64 _ (fun i hi => (ok i hi).2)) ?_ ?_
  · have stores : MemoryFrame c.d.frame.Contains (written c t).mem (launchClose c t).mem :=
      MemoryFrame.word _ _ _ (allowed c (i := 16) (by decide))
    rw [stores.read64 _ (c.loans.quietWord (flagsFit c.d yes.1).1)]
    exact Slot.ARM64.word_roundtrip _ _ _
  · change (launchClose c t).mem.read64 c.d.d.b.output = _
    rw [outputEq]
    exact Slot.ARM64.word_roundtrip _ _ _

end Quic.OnClose.ARM64
