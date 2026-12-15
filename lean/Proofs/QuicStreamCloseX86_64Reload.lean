import Proofs.QuicStreamCloseX86_64Effect
import Proofs.QuicStreamCloseUntouched

namespace Quic.StreamClose.X86_64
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
variable (c)

theorem flagValue (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    t.mem.readSize .q c.d.flagAddr = c.d.flags c.d.d.v.answer := by
  rw [(after c h).read64 _ (c.loans.quietWord (flagsFit c.d yes).1),c.flags]
  rfl

theorem frameWord (h : Back c t es) {i : Nat} (hi : i+8 ≤ 32)
    (sep : 8 ≤ i) :
    t.mem.readSize .q (atByte c.d.base i) = (launch c).mem.readSize .q (atByte c.d.base i) := by
  apply (changes c h).read64
  intro j hj
  exact c.loans.untouched (k := 0) (by simpa [atByte] using outputEq c) (by decide)
    (by omega) (.inr sep) hj

theorem reloaded (h : Back c t es) :
    t.mem.readSize .q (c.d.base+16) = c.s.regs.rbx ∧
    t.mem.readSize .q (c.d.base+24) = c.d.ret := by
  have f : MemoryFrame (c.d.d.b.stack os.profile).Contains (start c).mem (launch c).mem := by
    refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+23) ?_
    intro j hj
    have h := c.loans.stack
    have n : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
    simp only [Data.stack,n] at h
    unfold Region.Contains
    rw [n]
    change c.d.d.b.low.toNat ≤ (atByte (atByte c.d.d.b.low 16) j).toNat ∧
      (atByte (atByte c.d.d.b.low 16) j).toNat < c.d.d.b.low.toNat+24
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    omega
  constructor
  · refine (frameWord c h (i := 16) (by decide) (by decide)).trans ?_
    rw [f.read64]
    · exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
    · intro j hj
      have hb := c.loans.baseNat
      have ht := c.loans.stack
      simp only [Data.stack] at ht
      change ¬ (c.d.d.b.stack os.profile).Contains (atByte (atByte c.d.base 16) j)
      unfold Region.Contains
      rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
      simp only [Lookup.Buffers.stack] at hb ⊢
      omega
  · rw [(after c h).read64]
    · exact c.link
    · intro j hj bad
      have z : os.profile.stack = 8 := by cases os <;> rfl
      have ht := c.loans.stack
      have base := c.loans.baseNat
      simp only [Data.stack] at ht
      simp only [Region.Contains,Data.frame,z] at bad
      change _ ≤ (atByte (atByte c.d.base 24) j).toNat ∧
        (atByte (atByte c.d.base 24) j).toNat < _ at bad
      rw [disp (by rw [disp (by omega)];omega),disp (by omega)] at bad
      omega

end Quic.StreamClose.X86_64
