import Proofs.RISCV64ResidentWord
import Proofs.QuicCheckEventRISCV64Blocks
import Proofs.QuicCheckEventGeometry
import Proofs.QuicLookupRISCV64Memory
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.CheckEvent.RVBody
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
  retains : RetainsRAM c.g.s s

theorem Kept.st (h : Kept c s) : stable c.g s := by
  exact ⟨fun r no => (h.regs r no).symm,h.footprint,h.retains⟩

theorem Kept.set (h : Kept c s) (r : Register) (v : RegisterType r)
    (ok : scratch r) : Kept c (setReg s r v) := by
  refine ⟨?_,h.footprint,h.outside,h.retains⟩
  intro a na
  have ne : a ≠ r := by rintro rfl;exact na ok
  exact (read_put_other _ _ _ _ ne).trans (h.regs a na)

theorem Kept.phaseAt (h : Kept c s) (i : Nat) : Kept c (phase c s i) :=
  h.set .nextPC _ (by simp [scratch])

theorem Kept.patch (h : Kept c s) (loc v : Address) (ok : canWrite c.g loc)
    (inside : ∀ i < 8, writable c.g.d.a (atByte loc i)) :
    Kept c (patchWord s (c.g.physical loc) v) := by
  refine ⟨by rw [wordRegs];exact h.regs,?_,?_,h.retains.trans (.patchWordRAM s _ _)⟩
  · intro i protectedByte
    rw [h.footprint _ protectedByte,patchWord_outside]
    intro j hj eq
    apply c.grants.writesApart _ ok j hj
    rw [c.grants.writeLinear _ ok j hj]
    exact eq ▸ protectedByte
  · intro i out stack
    rw [patchWord_outside,h.outside _ out stack]
    intro j hj
    have ne := (inside j hj).elim (out _) (stack _)
    rw [c.grants.writeLinear _ ok j hj] at ne
    exact ne

def wordsAt (c : Call) (s : RAMMachine) (v : Address) := mappedBytes (mapping c.g s) v 8


abbrev field (c : Call) (i : Nat) := fields model c i

structure Live (c : Call) (s : RAMMachine) : Prop where
  kept : Kept c s
  sp : s.regs.get? .x2 = some (c.g.d.a.sp-16)
  lr : wordsAt c s (c.g.d.a.sp-8) = c.g.d.a.ret
  event : s.regs.get? .x10 = some (c.g.d.a.event)
  room : s.regs.get? .x11 = some (c.g.d.a.room)
  output : s.regs.get? .x12 = some (c.g.d.a.output)

def spot : Point → Nat
  | (.test .room) => 4
  | (.test .size) => 14
  | (.test .aligned) => 22
  | (.test .fits) => 30
  | (.test .k1) => 34
  | (.test .k2) => 44
  | (.test .k3) => 50
  | (.test .k4) => 56
  | (.test .k5) => 62
  | (.test .k6) => 68
  | (.test .k7) => 74
  | (.last .unknown) => 80
  | (.test .datagram) => 82
  | (.test .count) => 90
  | (.test .payload) => 100
  | (.last .addr24) => 108
  | (.test .dial) => 118
  | (.test .peer) => 126
  | (.last .addr32) => 138
  | (.test .openSize) => 150
  | (.last .opened) => 158
  | (.test .write) => 160
  | (.test .length) => 168
  | (.last .written) => 180
  | (.test .closeSize) => 182
  | (.last .closed) => 188
  | (.test .code) => 190
  | (.test .badCode) => 198
  | (.last .good) => 210
  | (.last .bad) => 214

def Fact (c : Call) (s : RAMMachine) : Point → Prop
  | (.test .size) => 16 ≤ c.g.d.a.count ∧ s.regs.get? .x7 = some (num c.g.d.a.count) ∧ s.regs.get? .x5 = some (16)
  | (.test .aligned) => 16 ≤ c.g.d.a.count ∧ s.regs.get? .x7 = some (num c.g.d.a.count) ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .fits) => 16 ≤ c.g.d.a.count ∧ s.regs.get? .x7 = some (num c.g.d.a.count) ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .k1) => 16 ≤ c.g.d.a.count ∧ (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .k2) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .k3) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .k4) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .k5) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .k6) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .k7) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 8)
  | (.test .datagram) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .count) => (field c 0).toNat ≤ c.g.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .payload) => (field c 0).toNat ≤ c.g.d.a.count ∧ 64 ≤ (field c 0).toNat ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x5 = some (field c 56) ∧ (field c 56).toNat < 65536
  | (.last .addr24) => 64 ≤ c.g.d.a.count
  | (.test .dial) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .peer) => 120 ≤ c.g.d.a.count
  | (.last .addr32) => 120 ≤ c.g.d.a.count
  | (.test .openSize) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .write) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .length) => (field c 0).toNat ≤ c.g.d.a.count ∧ 32 ≤ (field c 0).toNat ∧ s.regs.get? .x28 = some (field c 0) ∧ s.regs.get? .x6 = some (32)
  | (.test .closeSize) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .code) => (field c 0).toNat ≤ c.g.d.a.count ∧ s.regs.get? .x28 = some (field c 0)
  | (.test .badCode) => 32 ≤ c.g.d.a.count
  | _ => True

structure At (c : Call) (q : Point) (s : RAMMachine) : Prop extends Live c s where
  pc : s.regs.get? .PC = some (atByte c.g.d.a.entry (spot q))
  fact : Fact c s q

end Quic.CheckEvent.RVBody
