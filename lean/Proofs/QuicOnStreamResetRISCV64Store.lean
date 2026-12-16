import Proofs.RISCV64ResidentWord
import Proofs.QuicOnStreamResetRISCV64Tick
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Quic.HeapFree.RISCV64 (mappedRead reg)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]


theorem mappedWrite (c : Call) (s : RAMMachine) (loc v : Address)
    (written : canWrite c.g loc) :
    mappedBytes (mapping c.g (patchWord s (c.g.physical loc) v)) loc 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit _ loc 8 _ _ byte bit]
  have value := patchWord_byte s (c.g.physical loc) v (i / 8) byte
  have addr := c.grants.writeLinear loc written (i / 8) byte
  change (((patchWord s (c.g.physical loc) v).mem[(c.g.physical (atByte loc (i/8))).toNat]?).getD 0).getLsbD (i%8) = _
  rw [addr]
  unfold atByte
  rw [value]
  simp only [Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true,
    Bool.true_and]
  simpa only [Nat.add_comm (i % 8)] using congrArg v.getLsbD idx


theorem mappedOther (c : Call) (s : RAMMachine) (loc other v : Address)
    (written : canWrite c.g loc)
    (sep : ∀ i < 8, ∀ j < 8, atByte loc i ≠ atByte other j) :
    mappedBytes (mapping c.g (patchWord s (c.g.physical loc) v)) other 8 =
      mappedBytes (mapping c.g s) other 8 := by
  apply viewEq
  intro j hj
  simp only [mapping,resident,Lookup.RVBody.mapping,mappedRead]
  rw [patchWord_outside]
  intro i hi eq
  apply sep i hi j hj
  apply c.grants.writeInjective _ written _ i hi
  rw [c.grants.writeLinear _ written i hi]
  exact BitVec.eq_of_toNat_eq eq.symm

structure Kept (c : Call) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ StreamResetLocal.RISCV64.LocalScratch r → r ≠ .x1 → r ≠ .x2 → s.regs.get? r = c.g.s.regs.get? r
  footprint : ∀ i, c.g.footprint i → c.g.s.mem[i]? = s.mem[i]?
  outside : Frame c s
  retains : RetainsRAM c.g.s s

theorem Kept.st (h : Kept c s) : stable c.g s := by
  refine ⟨?_,h.footprint,h.retains⟩
  intro r no x y
  exact (h.regs r no x y).symm

theorem Kept.set (h : Kept c s) (r : Register) (v : RegisterType r)
    (ok : scratch r ∨ r = .x1 ∨ r = .x2) : Kept c (setReg s r v) := by
  refine ⟨?_,h.footprint,h.outside,h.retains⟩
  intro a na x y
  have ne : a ≠ r := by
    rintro rfl
    rcases ok with h | h | h
    · apply na
      simp [StreamResetLocal.RISCV64.LocalScratch,ScratchRegister,scratch] at h ⊢
      grind
    · exact x h
    · exact y h
  exact (read_put_other _ _ _ _ ne).trans (h.regs a na x y)

theorem Kept.phaseAt (h : Kept c s) (i : Nat) : Kept c (phase c s i) :=
  h.set .nextPC _ (by simp [scratch])

theorem Kept.patch (h : Kept c s) (loc v : Address) (ok : canWrite c.g loc)
    (inside : ∀ i < 8, c.g.d.writable (atByte loc i)) :
    Kept c (patchWord s (c.g.physical loc) v) := by
  refine ⟨by rw [wordRegs];exact h.regs,?_,?_,h.retains.trans (.patchWordRAM s _ _)⟩
  · intro i protectedByte
    rw [h.footprint _ protectedByte,patchWord_outside]
    intro j hj eq
    apply c.grants.writesApart _ ok j hj
    rw [c.grants.writeLinear _ ok j hj]
    exact eq ▸ protectedByte
  · intro i out
    rw [patchWord_outside,h.outside _ out]
    intro j hj
    have ne := out _ (inside j hj)
    rw [c.grants.writeLinear _ ok j hj] at ne
    exact ne

theorem stack (c : Call) {i : Nat} (hi : i = 0 ∨ i = 8 ∨ i = 24 ∨ i = 16) :
    canWrite c.g (atByte c.g.d.base i) ∧ inside c.g.d.frame (atByte c.g.d.base i) 8 := by
  have ht : c.g.d.d.b.low.toNat + (16+32) < 2^64 := c.grants.loans.stack
  have align : c.g.d.d.b.low.toNat % 16 = 0 := c.g.d.d.valid.aligned.2.2
  have hb : c.g.d.base.toNat = c.g.d.d.b.low.toNat + 16 := c.grants.loans.baseNat
  have eq := disp (base := c.g.d.base) (n := i) (by omega)
  have fit := c.grants.loans.localFit (i := i) (n := 8) (by change i+8 ≤ 32;omega)
  exact ⟨⟨by omega,.inl fit⟩,fit⟩

theorem low (c : Call) : canWrite c.g c.g.d.base ∧ inside c.g.d.frame c.g.d.base 8 := by
  simpa [atByte] using stack c (i := 0) (.inl rfl)

theorem high (c : Call) :
    canWrite c.g (c.g.d.base+8) ∧ inside c.g.d.frame (c.g.d.base+8) 8 :=
  stack c (i := 8) (.inr (.inl rfl))

theorem middle (c : Call) :
    canWrite c.g (c.g.d.base+16) ∧ inside c.g.d.frame (c.g.d.base+16) 8 :=
  stack c (i := 16) (.inr (.inr (.inr rfl)))

theorem top (c : Call) :
    canWrite c.g (c.g.d.base+24) ∧ inside c.g.d.frame (c.g.d.base+24) 8 :=
  stack c (i := 24) (.inr (.inr (.inl rfl)))

theorem Kept.spill (h : Kept c s) {i : Nat} (hi : i = 0 ∨ i = 8 ∨ i = 24 ∨ i = 16) (v : Address) :
    Kept c (patchWord s (c.g.physical (atByte c.g.d.base i)) v) :=
  h.patch _ _ (stack c hi).1 (fun j hj => .inl
    (c.grants.loans.localByte (i := i) (j := j) (by change i + j < 32;omega)))

end Quic.OnStreamReset.RVBody
