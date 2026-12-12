import Proofs.QuicPbKeyRISCV64Steps
import Proofs.QuicPbKeyBaseline
import Proofs.QuicPbKeyReference

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.PbKey.RISCV64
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

@[simp] theorem branchAboveEqual (a b : Address) :
    condition .BGEU a b = decide (b.toNat ≤ a.toNat) := by
  simp [condition, zopz0zKzJ_u, Sail.BitVec.toNatInt]

theorem rejectPath {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 66)) :
    ∃ u, Executes [event l.actualEntry 66, event l.actualEntry 68] t u ∧
      u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 2 ∧ ProtectedFrame s.footprint s.machine u ∧
      u.mem = t.mem := by
  let a := advance t .x10 2 (address l.actualEntry 68)
  let u := setPCs a (callReturn l)
  have step : Executes [event l.actualEntry 66] t a := stepAdd h .reject rfl f pc 0 rfl
  have fa := frame_trans f (frameAdvance _ t .x10 2 (address l.actualEntry 68) (by simp [ScratchRegister]))
  have ret : Executes [event l.actualEntry 68] a u :=
    stepReturn h (Or.inr rfl) fa (atAdvance _ _ _ _)
  exact ⟨u, step.append ret, atSetPCs _ _, by simp [u, a, setPCs, advance, put, Std.ExtDHashMap.get?_insert],
    frame_trans fa (frameSetPCs _ _ _), rfl⟩

theorem acceptPath {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 54))
    (tag start stop : Address)
    (ptr : t.regs.get? .x12 = some s.output)
    (tagged : t.regs.get? .x14 = some tag)
    (started : t.regs.get? .x16 = some start)
    (stopped : t.regs.get? .x15 = some stop) :
    ∃ u, Executes [writeAt l.actualEntry 54 (address s.output 0) 8,
        writeAt l.actualEntry 56 (address s.output 8) 8, writeAt l.actualEntry 60 (address s.output 16) 8,
        event l.actualEntry 62, event l.actualEntry 64] t u ∧
      u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧ ProtectedFrame s.footprint s.machine u ∧
      u.mem = (patchWord (patchWord (patchWord t (s.physicalAt s.output) tag)
        (address (s.physicalAt s.output) 8) start) (address (s.physicalAt s.output) 16) stop).mem := by
  let a := applyWord s t 0 tag (address l.actualEntry 56)
  let b := applyWord s a 1 start (address l.actualEntry 60)
  let c := applyWord s b 2 stop (address l.actualEntry 62)
  let d := advance c .x10 0 (address l.actualEntry 64)
  let u := setPCs d (callReturn l)
  have ea : Executes [writeAt l.actualEntry 54 (address s.output 0) 8] t a :=
    stepStore0 h tag f pc ptr tagged
  have fa := frameStore l s h t f 0 (by decide) tag (address l.actualEntry 56)
  have eb : Executes [writeAt l.actualEntry 56 (address s.output 8) 8] a b := by
    apply stepStore1 h start fa
    · simp [a, setPCs, put, Std.ExtDHashMap.get?_insert]
    · simpa [a, setPCs, put, Std.ExtDHashMap.get?_insert] using ptr
    · simpa [a, setPCs, put, Std.ExtDHashMap.get?_insert] using started
  have fb := frameStore l s h a fa 1 (by decide) start (address l.actualEntry 60)
  have ec : Executes [writeAt l.actualEntry 60 (address s.output 16) 8] b c := by
    apply stepStore2 h stop fb
    · simp [b, setPCs, put, Std.ExtDHashMap.get?_insert]
    · simpa [b, a, setPCs, put, Std.ExtDHashMap.get?_insert] using ptr
    · simpa [b, a, setPCs, put, Std.ExtDHashMap.get?_insert] using stopped
  have fc := frameStore l s h b fb 2 (by decide) stop (address l.actualEntry 62)
  have ed : Executes [event l.actualEntry 62] c d := by
    apply stepAdd h .accept rfl fc _ 0 rfl
    simp [c, setPCs, put, Std.ExtDHashMap.get?_insert]
  have fd := frame_trans fc (frameAdvance _ c .x10 0 (address l.actualEntry 64) (by simp [ScratchRegister]))
  have eu : Executes [event l.actualEntry 64] d u :=
    stepReturn h (Or.inl rfl) fd (atAdvance _ _ _ _)
  refine ⟨u, ea.append (eb.append (ec.append (ed.append eu))), atSetPCs _ _, ?_,
    frame_trans fd (frameSetPCs _ _ _), ?_⟩
  · simp [u, d, setPCs, advance, put, Std.ExtDHashMap.get?_insert]
  · change c.mem = _
    rw [show c = applyWord s b 2 stop (address l.actualEntry 62) from rfl, applyWordMemory]
    apply patchMemory
    rw [show b = applyWord s a 1 start (address l.actualEntry 60) from rfl, applyWordMemory]
    apply patchMemory
    rw [show a = applyWord s t 0 tag (address l.actualEntry 56) from rfl, applyWordMemory]
    simp [address]

theorem traceSafe (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent .linuxRV)).Contains e.pc ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ sites.map (address p.entry) := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite .linuxRV sites r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite .linuxRV sites r i)) = true := by
      cases r
      all_goals decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  exact approved_observation p g loc (approved _ loc hloc)

end Quic.PbKey.RISCV64
