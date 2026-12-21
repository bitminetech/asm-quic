import Proofs.RISCV64RegisterPresence
import Proofs.QuicV3RISCV64Tick
import Proofs.QuicV3Geometry
import Proofs.QuicLookupRISCV64Memory
import Proofs.QuicCloseTimerRISCV64Prefix

import Proofs.RISCV64Resident

noncomputable section
namespace Quic.V3.RVBody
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

open Quic.Lookup.RVBody (viewEq)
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
  simp only [mapping,mappedRead]
  rw [patchWord_outside]
  intro i hi eq
  apply sep i hi j hj
  apply c.grants.writeInjective _ written _ i hi
  rw [c.grants.writeLinear _ written i hi]
  exact BitVec.eq_of_toNat_eq eq.symm

structure Kept (c : Call) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → s.regs.get? r = c.g.s.regs.get? r
  footprint : ∀ i, c.g.footprint i → c.g.s.mem[i]? = s.mem[i]?
  outside : Frame c s
  resident : RetainsRAM c.g.s s
  present : RetainsRegs c.g.s s

theorem Kept.st (h : Kept c s) : stable c.g s := by
  exact ⟨fun r no => (h.regs r no).symm,h.footprint⟩

theorem Kept.set (h : Kept c s) (r : Register) (v : RegisterType r)
    (ok : scratch r) : Kept c (setReg s r v) := by
  refine ⟨?_,h.footprint,h.outside,h.resident,h.present.set r v⟩
  intro a na
  have ne : a ≠ r := by rintro rfl;exact na ok
  exact (read_put_other _ _ _ _ ne).trans (h.regs a na)

theorem Kept.phaseAt (h : Kept c s) (i : Nat) : Kept c (phase c s i) :=
  h.set .nextPC _ (by simp [scratch])

theorem Kept.patch (h : Kept c s) (loc v : Address) (ok : canWrite c.g loc)
    (inside : ∀ i < 8, c.g.d.a.result.Contains (atByte loc i)) :
    Kept c (patchWord s (c.g.physical loc) v) := by
  refine ⟨by rw [wordRegs];exact h.regs,?_,?_,
    h.resident.trans (RetainsRAM.patchList s (c.g.physical loc) (List.range 8)
      (fun i => (v >>> (8 * i)).setWidth 8)),h.present.wordStore _ _⟩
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

def wordsAt (c : Call) (s : RAMMachine) (v : Address) := mappedBytes (mapping c.g s) v 8

theorem publish {vs : List Address} (h : Published c.g.d.a (wordsAt c s) vs)
    (lt : vs.length < 4) (v : Address) :
    Published c.g.d.a (wordsAt c (patchWord s (c.g.physical (c.g.d.a.slot vs.length)) v)) (vs ++ [v]) := by
  have ok : canWrite c.g (c.g.d.a.slot vs.length) := ⟨rfl,_,lt,rfl⟩
  exact pubNext h (mappedWrite c s _ v ok)
    (fun i hi => mappedOther c s _ _ v ok (slotApart c.g.d lt hi))

end Quic.V3.RVBody
