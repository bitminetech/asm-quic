import Proofs.QuicOnCloseX86_64Entry
import Expected.QuicOnCloseX86_64World
import Proofs.QuicOnCloseValues

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

theorem inputs (n : Node c.d) (g : Installation c) (h : Back c t es) (yes : c.d.active) :
    Arguments c.d ((launchClose c t).mem.readSize .q) := by
  have kept := (passed c h yes g).kept
  have push : MemoryFrame (c.d.d.b.stack os.profile).Contains (reasoned c (written c t)).mem
      (launchClose c t).mem := by
    refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+88) ?_
    intro j hj
    have top := c.loans.stack
    have size : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
    simp only [Data.stack,size] at top
    unfold Region.Contains
    rw [size]
    change c.d.d.b.low.toNat ≤ (atByte (atByte c.d.d.b.low 16) j).toNat ∧
      (atByte (atByte c.d.d.b.low 16) j).toNat < c.d.d.b.low.toNat+24
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    omega
  refine arguments c.loans n yes c.values (fun x ok => kept.read64 _ (fun i hi => (ok i hi).2)) ?_ ?_
  · have first : MemoryFrame c.d.frame.Contains (written c t).mem (reasoned c (written c t)).mem := by
      refine MemoryFrame.word _ c.d.base 1 ?_
      intro j hj
      simpa [atByte] using c.loans.localByte (i := 0) (j := j) (by cases os <;> change 0+j < 24 <;> omega)
    have stores := first.trans (push.weaken (fun _ hit => c.loans.childIn.sub hit))
    rw [stores.read64 _ (c.loans.quietWord (flagsFit c.d yes.1).1),(writeRun c h yes.1 yes.2).2.1]
    exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
  · change (launchClose c t).mem.readSize .q c.d.d.b.output = _
    rw [outputEq,push.read64]
    · exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
    · intro j hj
      have hb := c.loans.baseNat
      have ht := c.loans.stack
      simp only [Data.stack] at ht
      have size := ownMin os.profile
      change ¬ (c.d.d.b.stack os.profile).Contains (atByte c.d.base j)
      unfold Region.Contains
      rw [disp (by omega)]
      simp only [Lookup.Buffers.stack] at hb ⊢
      omega

end Quic.OnClose.X86_64
