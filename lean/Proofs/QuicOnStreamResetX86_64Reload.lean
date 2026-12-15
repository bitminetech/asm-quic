import Proofs.QuicOnStreamResetX86_64Effect
import Proofs.QuicOnStreamResetUntouched

namespace Quic.OnStreamReset.X86_64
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

theorem frameWord (h : Back c t es) {i : Nat} (hi : i+8 ≤ 32)
    (sep : 8 ≤ i) :
    t.mem.readSize .q (atByte c.d.base i) = (launch c).mem.readSize .q (atByte c.d.base i) := by
  apply (changes c h).read64
  intro j hj
  exact c.loans.untouched (k := 0) (by simpa [atByte] using outputEq c) (by decide)
    (by cases os <;> change i+j < 32 <;> omega) (.inr sep) hj

theorem reloaded (h : Back c t es) :
    t.mem.readSize .q (c.d.base+16) = c.s.regs.rbx ∧
    t.mem.readSize .q (c.d.base+24) = c.d.ret ∧
    t.mem.readSize .q (c.d.base+8) = c.d.event := by
  have sz : ownSize os.profile = 32 := by cases os <;> rfl
  have f : MemoryFrame (c.d.d.b.stack os.profile).Contains (parked c).mem (launch c).mem := by
    refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+28) ?_
    intro j hj
    have h := c.loans.stack
    have n : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
    simp only [Data.stack,sz,n] at h
    unfold Region.Contains
    rw [n]
    change c.d.d.b.low.toNat ≤ (atByte (atByte c.d.d.b.low 16) j).toNat ∧
      (atByte (atByte c.d.d.b.low 16) j).toNat < c.d.d.b.low.toNat+24
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    omega
  have recover (i : Nat) (low : 8 ≤ i) (hi : i + 8 ≤ 32) :
      t.mem.readSize .q (atByte c.d.base i) = (parked c).mem.readSize .q (atByte c.d.base i) := by
    rw [frameWord c h hi low]
    apply f.read64
    intro j hj
    have hb := c.loans.baseNat
    have ht := c.loans.stack
    simp only [Data.stack,sz] at ht
    change ¬ (c.d.d.b.stack os.profile).Contains (atByte (atByte c.d.base i) j)
    unfold Region.Contains
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    simp only [Lookup.Buffers.stack] at hb ⊢
    omega
  refine ⟨(recover 16 (by decide) (by decide)).trans ?_,?_,
    (recover 8 (by decide) (by decide)).trans (Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _)⟩
  · let region := fun v => ∃ i : Nat, i < 8 ∧ v = atByte (c.d.base+8) i
    have keep : MemoryFrame region (start c).mem (parked c).mem :=
      MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
    rw [keep.read64]
    · exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
    · rintro i hi ⟨j,hj,eq⟩
      unfold atByte at eq
      have bound : BitVec.ofNat 64 i + 16#64 = BitVec.ofNat 64 j + 8#64 := by bv_omega
      have := congrArg BitVec.toNat bound
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
      omega
  · rw [(after c h).read64]
    · exact c.link
    · intro j hj bad
      have z : os.profile.stack = 8 := by cases os <;> rfl
      have ht := c.loans.stack
      have base := c.loans.baseNat
      simp only [Data.stack,sz] at ht
      simp only [Region.Contains,Data.frame,z,sz] at bad
      change _ ≤ (atByte (atByte c.d.base 24) j).toNat ∧
        (atByte (atByte c.d.base 24) j).toNat < _ at bad
      rw [disp (by rw [disp (by omega)];omega),disp (by omega)] at bad
      omega

end Quic.OnStreamReset.X86_64
