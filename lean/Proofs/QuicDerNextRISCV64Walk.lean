import Proofs.QuicDerNextRISCV64Steps
import Proofs.QuicDerNextBaseline
import Proofs.QuicDerNextReference

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerNext.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.Contract (Load Profile)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def applyWord (s : Guest) (t : RAMMachine) (j : Nat) (v : Address) (pc : Address) : RAMMachine :=
  put (patchWord (put t .nextPC pc) (address (s.physicalAt s.output) (8*j)) v) .PC pc

theorem frameStore (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (t : RAMMachine) (f : ProtectedFrame s.footprint s.machine t)
    (j : Nat) (hj : j < 3) (v pc : Address) :
    ProtectedFrame s.footprint s.machine (applyWord s t j v pc) := by
  apply frame_trans f
  apply frame_trans (frame_put s.footprint t .nextPC pc (by simp [ScratchRegister]))
  apply frame_trans (frame_patchWord s.footprint _ _ v ?_)
  · exact frame_put _ _ _ _ (by simp [ScratchRegister])
  · intro i hi
    change ¬ s.footprint (address (address (s.physicalAt s.output) (8*j)) i).toNat
    have sum : address (address (s.physicalAt s.output) (8*j)) i =
        address (s.physicalAt s.output) (8*j + i) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum]
    exact h.outputUnprotected _ (by omega)

@[simp] theorem patchRegisters (t : RAMMachine) (p v : Address) :
    (patchWord t p v).regs = t.regs := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

theorem patchMemory (t u : RAMMachine) (p v : Address) (mem : t.mem = u.mem) :
    (patchWord t p v).mem = (patchWord u p v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t u with
  | nil => exact mem
  | cons i rest ih =>
    apply ih
    simp [patchRAM, mem]

@[simp] theorem applyWordRegisters (s : Guest) (t : RAMMachine) (j : Nat) (v pc : Address) :
    (applyWord s t j v pc).regs = (setPCs t pc).regs := by
  simp [applyWord, setPCs, put]

@[simp] theorem applyWordMemory (s : Guest) (t : RAMMachine) (j : Nat) (v pc : Address) :
    (applyWord s t j v pc).mem =
      (patchWord t (address (s.physicalAt s.output) (8*j)) v).mem := by
  unfold applyWord
  apply patchMemory
  rfl

@[simp] theorem branchBelow (a b : Address) :
    condition .BLTU a b = decide (a.toNat < b.toNat) := by
  simp [condition, zopz0zI_u, Sail.BitVec.toNatInt]

@[simp] theorem branchEqual (a b : Address) :
    condition .BEQ a b = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [condition, bne_iff_ne, beq_iff_eq, ← BitVec.toNat_inj]

@[simp] theorem branchNe (a b : Address) :
    condition .BNE a b = decide (a.toNat ≠ b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [condition, bne_iff_ne, beq_iff_eq, ← BitVec.toNat_inj]

theorem traceSafe (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent .linuxRV)).Contains e.pc ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ sites.map (address p.entry) := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite .linuxRV sites r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite .linuxRV sites r i)) = true := by
      cases r
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  exact approved_observation p g loc (approved _ loc hloc)

end Quic.DerNext.RISCV64
