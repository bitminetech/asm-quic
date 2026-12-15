import Proofs.QuicOnCloseX86_64Effect
import Proofs.QuicOnCloseUntouched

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
variable (c)

theorem flagValue (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    t.mem.readSize .q c.d.flagAddr = c.d.flags c.d.d.v.answer := by
  rw [(after c h).read64 _ (c.loans.quietWord (flagsFit c.d yes).1)]
  exact (congrArg Fields.flags (c.values.2.2 yes)).symm

theorem frameWord (h : Back c t es) {i : Nat} (hi : i+8 ≤ 32)
    (sep : 8 ≤ i) :
    t.mem.readSize .q (atByte c.d.base i) = (launch c).mem.readSize .q (atByte c.d.base i) := by
  apply (changes c h).read64
  intro j hj
  have sz := ownMin os.profile
  exact c.loans.untouched (k := 0) (by simpa [atByte] using outputEq c) (by decide)
    (by omega) (.inr sep) hj

theorem reloaded (h : Back c t es) :
    t.mem.readSize .q (c.d.base+16) = c.s.regs.rbx ∧
    t.mem.readSize .q (c.d.base+24) = c.d.ret ∧
    t.mem.readSize .q (c.d.base+8) = c.d.event := by
  have f : MemoryFrame (c.d.d.b.stack os.profile).Contains (savedEvent c).mem (launch c).mem := by
    refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+28) ?_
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
  have kept {i : Nat} (hi : i = 8 ∨ i = 16) :
      t.mem.readSize .q (atByte c.d.base i) = (savedEvent c).mem.readSize .q (atByte c.d.base i) := by
    refine (frameWord c h (i := i) (by omega) (by omega)).trans (f.read64 _ ?_)
    intro j hj
    have hb := c.loans.baseNat
    have ht := c.loans.stack
    have sz := ownMin os.profile
    simp only [Data.stack] at ht
    change ¬ (c.d.d.b.stack os.profile).Contains (atByte (atByte c.d.base i) j)
    unfold Region.Contains
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    simp only [Lookup.Buffers.stack] at hb ⊢
    omega
  refine ⟨(kept (i := 16) (.inr rfl)).trans ?_,?_,(kept (i := 8) (.inl rfl)).trans
    (Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _)⟩
  · let r := fun x => ∃ j : Nat, j < 8 ∧ x = atByte (c.d.base+8) j
    have g : MemoryFrame r (start c).mem (savedEvent c).mem :=
      MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
    refine (g.read64 _ ?_).trans (Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _)
    rintro a ha ⟨b,hb,eq⟩
    unfold atByte at eq
    have same : 16#64 + BitVec.ofNat 64 a = 8#64 + BitVec.ofNat 64 b := by bv_omega
    have e := congrArg BitVec.toNat same
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at e
    omega
  · rw [(after c h).read64]
    · exact c.link
    · intro j hj bad
      have z : os.profile.stack = 8 := by cases os <;> rfl
      have ht := c.loans.stack
      have sz : ownSize os.profile = 32 := by cases os <;> rfl
      have base := c.loans.baseNat
      simp only [Data.stack] at ht
      simp only [Region.Contains,Data.frame,z,sz] at bad
      change _ ≤ (atByte (atByte c.d.base 24) j).toNat ∧
        (atByte (atByte c.d.base 24) j).toNat < _ at bad
      rw [disp (by rw [disp (by omega)];omega),disp (by omega)] at bad
      omega

end Quic.OnClose.X86_64
