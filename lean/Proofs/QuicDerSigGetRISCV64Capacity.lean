import Proofs.QuicDerSigGetRISCV64Stack

set_option maxRecDepth 1000000
set_option maxHeartbeats 250000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address callReturn)
open Quic.DerIntGet.RISCV64 (r reg Assignment GPR Resolved advance setPCs operandIndex rvOperand branchTest)

def prologueTrace (p : Public) : List Access :=
  [event p.entry 0, writeAt p.entry 4 (stackSlot p 8) 8]

def capacityTrace (p : Public) : List Access :=
  prologueTrace p ++
    [readAt p.entry 8 (address p.bounds 8) 8, event p.entry 12, event p.entry 16] ++
    if p.foundCapacity < 8 then [] else
      [readAt p.entry 20 (address p.bounds 16) 8, event p.entry 24, event p.entry 28]

def short (p : Public) : Prop := p.foundCapacity < 8 ∨ p.signatureCapacity < 64
instance (p : Public) : Decidable (short p) := inferInstanceAs (Decidable (_ ∨ _))

structure SavedEntry (p : Public) (g : Invocation) (s : RAMMachine) (f : Assignment) : Prop where
  sp : f .x2 = frameAddress p
  input : f .x10 = p.input
  bounds : f .x11 = p.bounds
  found : f .x12 = p.found
  signature : f .x13 = p.signature
  savedLink : savedWord p g s 8 = p.continuation

theorem SavedEntry.mem {p g s t f} (a : SavedEntry p g s f) (same : t.mem = s.mem) :
    SavedEntry p g t f :=
  ⟨a.sp, a.input, a.bounds, a.found, a.signature, by
    unfold savedWord liveWord view liveByte
    rw [same]
    exact a.savedLink⟩

theorem capacityPrefix {l g} (h : Loaded l g) :
    let p := key l g
    ∃ t f, Executes (capacityTrace p) g.machine t ∧
      Stage l g t (if short p then 184 else 32) f (callReturn l) ∧
      SavedEntry p g t f ∧ ByteFrame g p.stackWritable.Contains g.machine t := by
  let p := key l g
  change ∃ t f, Executes (capacityTrace p) g.machine t ∧
      Stage l g t (if short p then 184 else 32) f (callReturn l) ∧
      SavedEntry p g t f ∧ ByteFrame g p.stackWritable.Contains g.machine t
  let f := Quic.DerIntGet.RISCV64.entryRegs (calleeGuest l g g.machine)
  have a0 := initialStage h
  have f2 : f .x2 = p.sp := by
    obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp (h.registers .x2 (by decide))
    simp [f, p, Quic.DerIntGet.RISCV64.entryRegs, calleeGuest, GPR.register, key, reg, present]
  have f10 : f .x10 = p.input := by
    obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp (h.registers .x10 (by decide))
    simp [f, p, Quic.DerIntGet.RISCV64.entryRegs, calleeGuest, GPR.register, key, reg, present]
  have f11 : f .x11 = p.bounds := by
    obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp (h.registers .x11 (by decide))
    simp [f, p, Quic.DerIntGet.RISCV64.entryRegs, calleeGuest, GPR.register, key, reg, present]
  have f12 : f .x12 = p.found := by
    obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp (h.registers .x12 (by decide))
    simp [f, p, Quic.DerIntGet.RISCV64.entryRegs, calleeGuest, GPR.register, key, reg, present]
  have f13 : f .x13 = p.signature := by
    obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp (h.registers .x13 (by decide))
    simp [f, p, Quic.DerIntGet.RISCV64.entryRegs, calleeGuest, GPR.register, key, reg, present]
  obtain ⟨s4, enter, a4, mem4⟩ := a0.add' h .x2 (some .x2) (-80) (frameAddress p) (by decide) rfl
    (by change f .x2 + (-80#64) = p.sp - 80#64; rw [f2]; bv_omega)
  let f4 := f.set .x2 (frameAddress p)
  have f4sp : f4 .x2 = frameAddress p := rfl
  have val (pc : Address) : (rX_bits (r 1)).run (put s4 .nextPC pc) =
      .ok (callReturn l) (put s4 .nextPC pc) :=
    linkOperand ((read_put_other _ _ _ _ (by decide)).trans a4.lr)
  obtain ⟨s8, save, a8, frame, linkSaved, _⟩ :=
    a4.storeStack h 1 8 (by decide) (callReturn l) (by decide) rfl f4sp val
  have readBounds : f4 .x11 = p.bounds := f11
  obtain ⟨s12, foundRead, a12, mem12⟩ := a8.loadBounds h 1 (by decide) (by decide) rfl readBounds
  obtain ⟨s16, foundMin, a16, mem16⟩ := a12.add' h .x6 none 8 8 (by decide) rfl rfl
  let onFound := if p.foundCapacity < 8 then 184 else 20
  have directionFound :
      (if branchTest .BLTU (word g (address p.bounds 8)) 8 then 184 else 20) = onFound := by
    change (if decide (p.foundCapacity < 8) then 184 else 20) = _
    by_cases sh : p.foundCapacity < 8 <;> simp [onFound, sh]
  obtain ⟨sA, checkFound, aA, memA⟩ := a16.branch' h (some .x5) (some .x6) onFound .found directionFound
  have nextFrame : ByteFrame g p.stackWritable.Contains g.machine sA := by
    intro x off
    have same := memA.trans (mem16.trans mem12)
    change (sA.mem[(g.physicalAt x).toNat]?).getD 0 = _
    rw [same]
    exact (frame x off).trans (by unfold liveByte; rw [mem4])
  have savA : SavedEntry p g sA ((f4.set .x5 (word g (address p.bounds 8))).set .x6 8) :=
    ⟨f4sp, f10, f11, f12, f13, by
      have entry : SavedEntry p g s8 f4 := ⟨f4sp, f10, f11, f12, f13, linkSaved⟩
      exact (entry.mem (memA.trans (mem16.trans mem12))).savedLink⟩
  have before := enter.append (save.append (foundRead.append (foundMin.append checkFound)))
  by_cases found : p.foundCapacity < 8
  · have at184 : Stage l g sA 184 ((f4.set .x5 (word g (address p.bounds 8))).set .x6 8) (callReturn l) := by simpa only [onFound, if_pos found] using aA
    refine ⟨sA, _, ?_, by simpa only [short, found, true_or, if_true] using at184, savA, nextFrame⟩
    simp only [capacityTrace, prologueTrace, if_pos found, List.append_nil]
    exact before
  · have at20 : Stage l g sA 20 ((f4.set .x5 (word g (address p.bounds 8))).set .x6 8) (callReturn l) := by simpa only [onFound, if_neg found] using aA
    obtain ⟨s24, sigRead, a24, mem24⟩ := at20.loadBounds h 2 (by decide) (by decide) rfl savA.bounds
    obtain ⟨s28, sigMin, a28, mem28⟩ := a24.add' h .x6 none 64 64 (by decide) rfl rfl
    have directionSignature :
        (if branchTest .BLTU (word g (address p.bounds 16)) 64 then 184 else 32) =
          (if short p then 184 else 32) := by
      change (if decide (p.signatureCapacity < 64) then 184 else 32) = _
      by_cases sig : p.signatureCapacity < 64 <;> simp [short, found, sig]
    obtain ⟨t, checkSig, stage, same⟩ := a28.branch' h (some .x5) (some .x6) _ .signature directionSignature
    have finalMem := same.trans (mem28.trans mem24)
    refine ⟨t, _, ?_, stage, ?_, ?_⟩
    · simp only [capacityTrace, if_neg found]
      exact before.append (sigRead.append (sigMin.append checkSig))
    · let fA := (f4.set .x5 (word g (address p.bounds 8))).set .x6 8
      change SavedEntry p g t ((fA.set .x5 (word g (address p.bounds 16))).set .x6 64)
      have saved : SavedEntry p g t fA := savA.mem finalMem
      refine ⟨?_, ?_, ?_, ?_, ?_, saved.savedLink⟩
      · simp only [Assignment.set, if_neg (by decide : GPR.x2 ≠ .x6), if_neg (by decide : GPR.x2 ≠ .x5)]
        exact saved.sp
      · simp only [Assignment.set, if_neg (by decide : GPR.x10 ≠ .x6), if_neg (by decide : GPR.x10 ≠ .x5)]
        exact saved.input
      · simp only [Assignment.set, if_neg (by decide : GPR.x11 ≠ .x6), if_neg (by decide : GPR.x11 ≠ .x5)]
        exact saved.bounds
      · simp only [Assignment.set, if_neg (by decide : GPR.x12 ≠ .x6), if_neg (by decide : GPR.x12 ≠ .x5)]
        exact saved.found
      · simp only [Assignment.set, if_neg (by decide : GPR.x13 ≠ .x6), if_neg (by decide : GPR.x13 ≠ .x5)]
        exact saved.signature
    · intro x off
      change (t.mem[(g.physicalAt x).toNat]?).getD 0 = _
      rw [finalMem]
      exact nextFrame x off

end Quic.DerSigGet.RISCV64
