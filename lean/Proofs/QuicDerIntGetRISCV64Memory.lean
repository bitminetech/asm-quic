import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntGetRISCV64Core

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def patchNext (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (m : RAMMachine) (v : Address) :=
  patchWord m (s.physicalAt (key l s).next) v

def patchMagnitude (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (m : RAMMachine)
    (i : Nat) (v : BitVec 8) :=
  patchRAM m (s.physicalAt (address (key l s).magnitude i)) v

theorem nextWritable {l s} (h : Loaded l s) (fit : 8 ≤ s.extents.next) (i : Nat) (hi : i < 8) :
    Writable (key l s) s.extents (address (key l s).next i) :=
  .inl (contains_of_index _ h.geometry.nextValid (by omega))

theorem magnitudeWritable {l s} (h : Loaded l s) (i : Nat) (hi : i < s.extents.magnitude) :
    Writable (key l s) s.extents (address (key l s).magnitude i) :=
  .inr (contains_of_index _ h.geometry.magnitudeValid hi)

theorem patchNextFrame {l s} (h : Loaded l s) (m : RAMMachine) (fit : 8 ≤ s.extents.next) (v : Address) :
    ResidentFrame s.footprint m (patchNext l s m v) := by
  apply resident_patchWord
  intro i hi
  change ¬ s.footprint (address (s.physicalAt (key l s).next) i).toNat
  rw [← h.nextPhysical i (by omega) hi]
  exact h.outputUnprotected _ (nextWritable h fit i hi)

theorem patchMagnitudeFrame {l s} (h : Loaded l s) (m : RAMMachine)
    (i : Nat) (hi : i < s.extents.magnitude) (v : BitVec 8) :
    ResidentFrame s.footprint m (patchMagnitude l s m i v) :=
  resident_patch _ m _ v (h.outputUnprotected _ (magnitudeWritable h i hi))

theorem readMagnitudePatch {l s} (h : Loaded l s) (m : RAMMachine) (q : Address) (i : Nat)
    (within : i < s.extents.magnitude) (v : BitVec 8) :
    liveByte s (patchMagnitude l s m i v) q =
      if q = address (key l s).magnitude i then v else liveByte s m q := by
  by_cases same : q = address (key l s).magnitude i
  · subst q
    rw [if_pos rfl]
    unfold liveByte patchMagnitude
    rw [patchRAM_at]
    rfl
  · rw [if_neg same]
    unfold liveByte patchMagnitude
    rw [patchRAM_outside]
    intro eq
    exact same (h.outputNoSynonym _ (magnitudeWritable h i within) q (BitVec.eq_of_toNat_eq eq.symm)).symm

theorem readNextOther {l s} (h : Loaded l s) (m : RAMMachine) (q v : Address)
    (fit : 8 ≤ s.extents.next) (outside : ¬ (region (key l s).next 8).Contains q) :
    liveByte s (patchNext l s m v) q = liveByte s m q := by
  unfold liveByte patchNext
  rw [patchWord_outside]
  intro i hi eq
  have pt : s.physicalAt q = s.physicalAt (address (key l s).next i) := by
    rw [h.nextPhysical i (by omega) hi]
    exact BitVec.eq_of_toNat_eq eq
  have wr := contains_of_index (key l s).next (valid_mono fit h.geometry.nextValid) hi
  exact outside ((h.outputNoSynonym _ (nextWritable h fit i hi) q pt.symm).symm ▸ wr)

theorem readNextPatch {l s} (h : Loaded l s) (m : RAMMachine) (fit : 8 ≤ s.extents.next) (v : Address) :
    mappedBytes (view s (patchNext l s m v)) (key l s).next 8 = v := by
  let a := (key l s).next
  let t := patchNext l s m v
  have read (i : Nat) (hi : i < 8) :
      liveByte s t (address a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold liveByte t patchNext
    have phys : s.physicalAt (address a i) = address (s.physicalAt a) i := h.nextPhysical i (by omega) hi
    rw [phys]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte m _ v i hi)
  change mappedBytes (view s t) a 8 = v
  conv => lhs; arg 2; rw [← address_zero a]
  have nextAddr (i : Nat) : address a i + 1#64 = address a (i+1) := nextAddress _ _ _
  simp only [mappedBytes, view, nextAddr]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

structure WrittenBlock (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (m : RAMMachine)
    (events : List Access) (i : Nat) (f : Assignment)
    (readAfter : Address → BitVec 8) : Prop where
  finished : ∃ t, Executes events m t ∧ Located l s t i f ∧
    liveByte s t = readAfter ∧ {t with regs := m.regs, mem := m.mem} = m

theorem Located.storeNext {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (src : Option GPR) (site : WordStoreAt i (operandIndex src))
    (fit : 8 ≤ s.extents.next) (ptr : f .x12 = (key l s).next) :
    WrittenBlock l s m [writeAt l.actualEntry i (key l s).next 8] (i+4)
      f (liveByte s (patchNext l s m (rvOperand f src))) := by
  let pc := address l.actualEntry (i+4)
  let staged := put m .nextPC pc
  let written := patchNext l s staged (rvOperand f src)
  let t := put written .PC pc
  have run := stepStoreWord h site (rvOperand f src) fit a.frame a.pc
    (by simpa [GPR.register, GPR.type, ptr] using a.regs .x12)
    (fun next => (a.regs.stage next).operand src)
  have frame := resident_trans a.frame
    (resident_trans (resident_put _ m .nextPC pc (by simp [ScratchRegister]))
      (resident_trans (patchNextFrame h staged fit _) (resident_put _ written .PC pc (by simp [ScratchRegister]))))
  have regs : Resolved written f := (a.regs.stage pc)
  exact ⟨t, run, ⟨read_put _ _ _, frame, regs.pc _ _ (by intro r; cases r <;> decide)⟩,
    rfl, by cases m <;> rfl⟩

theorem Located.storeMagnitude {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (src : Option GPR) (site : ByteStoreAt i (operandIndex src)) (j : Nat)
    (fit : j < s.extents.magnitude) (ptr : f .x13 = address (key l s).magnitude j) :
    WrittenBlock l s m [writeAt l.actualEntry i (address (key l s).magnitude j) 1] (i+4) f
      (liveByte s (patchMagnitude l s m j ((rvOperand f src).truncate 8))) := by
  let pc := address l.actualEntry (i+4)
  let staged := put m .nextPC pc
  let written := patchMagnitude l s staged j ((rvOperand f src).truncate 8)
  let t := put written .PC pc
  have run := stepStoreByte h site fit a.frame a.pc (rvOperand f src)
    (by simpa [GPR.register, GPR.type, ptr] using a.regs .x13)
    (fun next => (a.regs.stage next).operand src)
  have frame := resident_trans a.frame
    (resident_trans (resident_put _ m .nextPC pc (by simp [ScratchRegister]))
      (resident_trans (patchMagnitudeFrame h staged j fit _) (resident_put _ written .PC pc (by simp [ScratchRegister]))))
  have regs : Resolved written f := (a.regs.stage pc)
  exact ⟨t, run, ⟨read_put _ _ _, frame, regs.pc _ _ (by intro r; cases r <;> decide)⟩,
    rfl, by cases m <;> rfl⟩

theorem patchWord_mem_congr {s t : RAMMachine} (mem : t.mem = s.mem) (a v : Address) :
    (patchWord t a v).mem = (patchWord s a v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t s with
  | nil => exact mem
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, mem]

end Quic.DerIntGet.RISCV64
