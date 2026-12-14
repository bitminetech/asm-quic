import Proofs.QuicCvPutRISCV64Word
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def byteStore (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (next : Address) : RAMMachine :=
  put (patchRAM (put t .nextPC next) (s.physicalAt a) v) .PC next

def wordStore (s : Guest) (t : RAMMachine) (a : Address) (v next : Address) : RAMMachine :=
  put (patchWord (put t .nextPC next) (s.physicalAt a) v) .PC next


theorem liveAt {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity)
    (j : Nat) (lo : 8 ≤ j) (hi : j < 154) :
    (liveOutput (key l s)).Contains (atOffset (key l s).output j) := by
  have inside := inside_offset (live_valid e.geometry ok)
    (show j-8 < 154-8 by omega)
  change (liveOutput (key l s)).Contains (atOffset (atOffset (key l s).output 8) (j-8)) at inside
  rwa [offset_add,Nat.add_sub_of_le lo] at inside

theorem outputAt {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity)
    (j : Nat) (hi : j < 154) :
    (outputRegion (key l s)).Contains (atOffset (key l s).output j) :=
  inside_offset e.geometry.validOutput (Nat.lt_of_lt_of_le hi (onSuccess e.geometry ok))

theorem MachineFrame.storeByte {l s t} (e : Loaded l s) (f : MachineFrame s t)
    (ok : requiredSize ≤ (key l s).capacity) (j : Nat) (hj : ByteStore j)
    (v : BitVec 8) (next : Address) :
    let a := atOffset (key l s).output j
    let u := byteStore s t a v next
    MachineFrame s u ∧ Writes a [UInt8.ofBitVec v] (liveByte s t) (liveByte s u) := by
  let a := atOffset (key l s).output j
  have n := frame_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have live := liveAt e ok j (Nat.le_trans (by decide : 8 ≤ 120) hj.1) hj.2
  have b := frame_patch s.footprint (put t .nextPC next) (s.physicalAt a) v (e.writeUnprotected ok a live)
  refine ⟨⟨frame_trans f.1 (frame_trans (frame_trans n b)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩,?_⟩
  change Writes a _ (liveByte s t) (liveByte s (patchRAM t (s.physicalAt a) v))
  apply Writes.one
  · simp [liveByte,patchRAM_at]
  · intro q neq
    have no : (s.physicalAt q).toNat ≠ (s.physicalAt a).toNat :=
      fun h => neq (e.noSynonym a (outputAt e ok j hj.2) q (BitVec.eq_of_toNat_eq h.symm)).symm
    unfold liveByte
    rw [patchRAM_outside _ _ _ _ no]

theorem MachineFrame.storeWord {l s t} (e : Loaded l s) (f : MachineFrame s t)
    (ok : requiredSize ≤ (key l s).capacity) {i j imm} (row : WordAt i j imm)
    (v next : Address) :
    let a := atOffset (key l s).output j
    let u := wordStore s t a v next
    MachineFrame s u ∧ Writes a (octets v 8) (liveByte s t) (liveByte s u) := by
  let a := atOffset (key l s).output j
  have hj : 8 ≤ j ∧ j+8 ≤ 120 ∧ j ∈ wordOffsets := by cases row <;> decide
  have cont (x : Nat) (hx : x < 8) : s.physicalAt (atOffset a x) = atOffset (s.physicalAt a) x :=
    e.wordContiguous j hj.2.2 x hx
  have n := frame_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have separate (x : Nat) (hx : x < 8) :
      ¬s.footprint (atOffset (s.physicalAt a) x).toNat := by
    rw [← cont x hx]
    apply e.writeUnprotected ok
    unfold a
    rw [offset_add]
    exact liveAt e ok _ (by omega) (by omega)
  have b := frame_patchWord s.footprint (put t .nextPC next) (s.physicalAt a) v separate
  refine ⟨⟨frame_trans f.1 (frame_trans (frame_trans n b)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩,?_⟩
  change Writes a _ (liveByte s t) (liveByte s (patchWord t (s.physicalAt a) v))
  constructor
  · intro x hx
    simp only [octets,List.length_map,List.length_range] at hx
    simp only [octets,List.getElem_map,List.getElem_range,liveByte,cont x hx]
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) (patchWord_byte t _ v x hx)
  · intro q neq
    simp only [octets,List.length_map,List.length_range] at neq
    have no (x : Nat) (hx : x < 8) :
        (s.physicalAt q).toNat ≠ (atOffset (s.physicalAt a) x).toNat := by
      rw [← cont x hx]
      intro h
      have out : (outputRegion (key l s)).Contains (atOffset a x) := by
        unfold a
        rw [offset_add]
        exact outputAt e ok _ (by omega)
      exact neq x hx (e.noSynonym _ out q (BitVec.eq_of_toNat_eq h.symm)).symm
    unfold liveByte
    rw [patchWord_outside _ _ _ _ no]

theorem mappedRole {l s t} (e : Loaded l s) (fr : MachineFrame s t) :
    mappedBytes (view s t) (key l s).role 8 = read64 s (key l s).role := by
  let a := (key l s).role
  have same (j : Nat) (hi : j < 8) :
      (view s t).byteAt (atOffset a j) = (view s s.machine).byteAt (atOffset a j) := by
    change liveByte _ _ _ = liveByte _ _ _
    unfold liveByte
    rw [← fr.1.2 _ (e.protectRead a 8 (.inl ⟨rfl,Or.inr rfl⟩) j hi)]
  have aux (j n : Nat) (fit : j+n ≤ 8) :
      mappedBytes (view s t) (atOffset a j) n = mappedBytes (view s s.machine) (atOffset a j) n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => exact same _ (by omega)
      | succ n =>
        simp only [mappedBytes.eq_3,same j (by omega)]
        rw [addOne a j, ih _ (by omega)]
  simpa [a,atOffset,read64] using aux 0 8 (by decide)

end Quic.CvPut.RISCV64
