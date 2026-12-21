import Proofs.QuicV2RISCV64CopyOps
import Proofs.QuicV2RISCV64Branch

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Sail.ConcurrencyInterfaceV1.PreSail

private theorem load_octet {q : RAMMachine} (b : BitVec 8)
    (read : (vmem_read (.Regidx 16) 0 1 (.Load .Data) false false false).run q = .ok (.Ok b) q) :
    (execute_LOAD 0 (.Regidx 16) (.Regidx 16) true 1).run q =
      .ok (.Retire_Success ()) (put q .x16 (b.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD,run_bind,width,imm]
  erw [read]
  simp only [run_bind]
  rfl

private theorem store_octet {q : RAMMachine} (dst physical : Address) (b : BitVec 8)
    (ram : OrdinaryByteWrite q dst physical) (atDst : q.regs.get? .x17 = some dst)
    (byteValue : q.regs.get? .x16 = some (b.zeroExtend 64)) :
    (execute_STORE 0 (.Regidx 16) (.Regidx 17) 1).run q =
      .ok (.Retire_Success ()) (patchRAM q physical b) := by
  have ptr : (rX_bits (.Regidx 17)).run q = .ok dst q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x17 dst atDst
  have read : (rX_bits (.Regidx 16)).run q = .ok (b.zeroExtend 64) q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x16 _ byteValue
  have write := registerByteWrite (off := 0) (.Regidx 17) ptr (by simpa using ram) b
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run q = .ok () q := rfl
  have low : (Sail.BitVec.extractLsb (b.zeroExtend 64) ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) = b := by
    change ((b.zeroExtend 64).extractLsb' 0 8).setWidth 8 = b
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp [BitVec.zeroExtend]
  simp only [execute_STORE,run_bind,run_pure,width,read]
  erw [low,write]
  rfl



def octet (g : Guest) (i : Nat) := g.read g.s (relativeAddress g.wire (g.key.first + i))
def stageByte (g : Guest) (m : RAMMachine) (i : Nat) :=
  patchRAM m (g.phys (slot g (112 + i))) (octet g i)

theorem moved (g : Guest) (i : Nat) :
    relativeAddress (cursor g.key) i = relativeAddress g.wire (g.key.first + i) := along _ _ _

theorem run84 (h : Grants g) (f : Frame g m) (pc : At g m 84) (i : Nat)
    (hi : g.key.first + i < g.n.toNat)
    (src : m.regs.get? .x16 = some (relativeAddress (cursor g.key) i)) :
    Chain g m [rd g.key 84 (relativeAddress (cursor g.key) i) 1]
      (assign g m 88 .x16 ((octet g i).zeroExtend 64)) := by
  let q := phase g m 88
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (by simp [accessAt,src]) ?_ (.done _)
  apply ret h f pc 35 (by decide) rfl (by decide) (by decide) 88 rfl (spot g 88)
    (t := put q .x16 ((octet g i).zeroExtend 64))
  · rw [moved] at src
    have ptr := x16 (m := q) ((read_put_other _ _ _ _ (by decide)).trans src)
    let p := relativeAddress g.wire (g.key.first + i)
    have ok : readable g (p+0#64) 1 := .inr (.inl ⟨rfl,_,hi,BitVec.add_zero _⟩)
    obtain ⟨ram,unmasked⟩ := h.read _ fq _ _ ok
    obtain ⟨mode,grant⟩ := h.mode _ fq
    have read := registerWidth1Read (rx 16) ptr unmasked g.status mode
      ((fq.regs _ (by decide)).trans h.statusReg) h.mp ((fq.regs _ (by decide)).trans h.privilege)
      grant ram (Nat.mod_one _)
    rw [BitVec.add_zero] at read
    have eq : mappedBytes (g.view q) p 1 = octet g i := fq.input h hi
    rw [eq] at read
    exact load_octet _ read
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run92 (h : Grants g) (f : Frame g m) (pc : At g m 92) (i : Nat)
    (hi : i < 8) (dst : m.regs.get? .x17 = some (slot g (112 + i)))
    (src : m.regs.get? .x16 = some ((octet g i).zeroExtend 64)) :
    Chain g m [wr g.key 92 (cell g.key (112 + i)) 1]
      (put (stageByte g (phase g m 96) i) .PC (spot g 96)) := by
  let q := phase g m 96
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) ?_ ?_ (.done _)
  · change accessAt m 92 = some (none,some (slot g (112 + i),1))
    simp [accessAt,dst]
  apply ret h f pc 37 (by decide) rfl (by decide) (by decide) 96 rfl (spot g 96)
    (t := stageByte g q i)
  · exact store_octet _ _ _ (h.byte _ fq i hi)
      ((read_put_other _ _ _ _ (by decide)).trans dst) ((read_put_other _ _ _ _ (by decide)).trans src)
  · exact read_put _ _ _

theorem byteHere (g : Guest) (m : RAMMachine) (i : Nat) :
    g.read (stageByte g m i) (slot g (112 + i)) = octet g i := by
  unfold Guest.read stageByte
  rw [patchRAM_at]
  rfl

theorem byteOther (h : Grants g) {i j : Nat} (hi : i < 8) (hj : j < 160) (diff : j ≠ 112 + i) :
    g.read (stageByte g m i) (slot g j) = g.read m (slot g j) := by
  unfold Guest.read stageByte
  rw [patchRAM_outside _ _ _ _ (h.stackNe hj (by omega) diff)]

theorem wordAfter (h : Grants g) {i j : Nat} (hi : i < 8) (hj : j < 20) (diff : j ≠ 14) :
    g.word (stageByte g m i) (slot g (8*j)) = g.word m (slot g (8*j)) := by
  apply wordSame
  intro k hk
  unfold slot
  rw [along]
  exact byteOther h hi (j := 8*j+k) (by omega) (by omega)

theorem Safe.stage (f : Safe g m) (h : Grants g) {i : Nat} (hi : i < 8) : Safe g (stageByte g m i) := by
  have ram : ∀ n, MemoryFrame g m n → MemoryFrame g (stageByte g m i) n := by
    intro n hn j hj
    unfold stageByte
    rw [patchRAM_outside _ _ _ _ (hj.1 (112 + i) (by omega)),hn j hj]
  refine ⟨⟨f.regs,ram 24 f.ram,f.retains.trans (.patchByte m (g.phys (slot g (112 + i))) (octet g i))⟩,f.sp,?_,ram 0 f.untouched,fun r live => f.present r live⟩
  intro j hj
  rw [wordAfter h hi (by omega) (by omega),f.kept j hj]

end Quic.V2.RISCV64
