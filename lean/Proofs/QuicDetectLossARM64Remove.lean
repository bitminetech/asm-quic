import Proofs.QuicDetectLossARM64Calls

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000

private abbrev addr := instructionAddress

/-- A newly lost record reaches the linked removal call with an ACK flag
of zero and the selected pending-record pointer unchanged. -/
theorem remove_lost_call (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 127) :
    ∃ t, Fetched (program base) s [.fetch (addr base 127) 4, .fetch (addr base 128) 4] t ∧
      t.pc = addr base 128 - 2368 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 1#5 = 0 ∧ value t 30#5 = addr base 129 ∧
      ∀ r : BitVec 5, r ≠ 1#5 → r ≠ 30#5 → value t r = value s r := by
  let clear := Instr.moveWide .W64 .MOVZ (.gpr 1) 0 0
  let call := Instr.bl (-2368)
  let a := (set s 1 0).setPC (addr base 128)
  let t := (set a 30 (addr base 129)).setPC (addr base 128 - 2368)
  have clearEffect : (program base).evalInst clear s = a := by
    simp [clear, Program.evalInst, execInstWithSvc, a, set, State.setPC, State.advancePC,
      State.writeReg64, State.writeReg, pc, addr, instructionAddress, BitVec.add_assoc]
  have callEffect : (program base).evalInst call a = t := by
    change ((a.writeReg64 .lr (a.pc + 4)).setPC (a.pc + (-2368))) = _
    have target : addr base 128 + (-2368) = addr base 128 - 2368 := by bv_omega
    have resume : addr base 128 + 4 = addr base 129 := by simp [addr, instructionAddress, BitVec.add_assoc]
    rw [show a.pc = addr base 128 from rfl, target, resume]
    rfl
  have dispatch := stepAt base a t t ⟨128, by decide⟩ call image running rfl
    (by decide +kernel) callEffect (.done t)
  have run := stepAt base s a t ⟨127, by decide⟩ clear image running pc
    (by decide +kernel) clearEffect dispatch
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, ?_⟩
  · simpa only [observe, clear, call, pc, show a.pc = addr base 128 from rfl] using run
  all_goals
    try (intro r h1 h30)
    simp [t, a, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, *]

/-- The linked removal return continues at the sent-count loop head. -/
theorem remove_lost_resume (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 129) :
    Fetched (program base) s [.fetch (addr base 129) 4] (s.setPC (addr base 55)) := by
  let jump := Instr.b (-296)
  have effect : (program base).evalInst jump s = s.setPC (addr base 55) := by
    change s.setPC (s.pc + (-296)) = _
    rw [pc]
    simp [addr, instructionAddress, BitVec.add_assoc]
  have run := stepAt base s (s.setPC (addr base 55)) _ ⟨129, by decide⟩ jump image running pc
    (by decide +kernel) effect (.done _)
  simpa only [observe, jump, pc] using run

/-- What the detector needs from the actual linked removal execution.
The caller's registered write footprint controls which other bytes may
change when in-flight accounting and frame references are updated. -/
structure LostRemovalReturn (base : Word) (writes : Word → Prop) (s t : State) : Prop where
  execution : ∃ events, Fetched (program base) s events t
  resume : t.pc = addr base 129
  stack : t.sp = s.sp
  running : t.status = .Running
  image : HasImage base t.mem
  inactive : t.mem.read64 (value s 0#5 + 16) =
    s.mem.read64 (value s 0#5 + 16) &&& ~~~(0x1000000 : Word)
  preserved : ∀ address, ¬ writes address → t.mem.cells address = s.mem.cells address
  registers : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → value t r = value s r

/-- The explicit compositional premise is discharged by an independently
checked record_gone proof at this linked entry. -/
def LostRemovalPremise (base : Word) (writes : Word → Prop) (s : State) : Prop :=
  ∀ a : State, a.pc = addr base 128 - 2368 → a.mem = s.mem →
    a.sp = s.sp → a.status = .Running → value a 1#5 = 0 →
    value a 30#5 = addr base 129 → value a 0#5 = value s 0#5 →
    value a 19#5 = value s 19#5 → value a 27#5 = value s 27#5 →
    ∃ t : State, LostRemovalReturn base writes a t

/-- Linked setup and continuation composed with the typed callee premise. -/
theorem remove_lost_linked (base : Word) (s : State) (writes : Word → Prop)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 127) (callee : LostRemovalPremise base writes s) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem.read64 (value s 0#5 + 16) = s.mem.read64 (value s 0#5 + 16) &&& ~~~(0x1000000 : Word) ∧
      (∀ address, ¬ writes address → t.mem.cells address = s.mem.cells address) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → value t r = value s r := by
  obtain ⟨a, setup, aPC, aMem, aSP, aLive, aNoAck, aLR, aRegs⟩ := remove_lost_call base s image running pc
  have aRecord := aRegs 0#5 (by decide) (by decide)
  have aConn := aRegs 19#5 (by decide) (by decide)
  have aState := aRegs 27#5 (by decide) (by decide)
  obtain ⟨b, ret⟩ := callee a aPC aMem aSP aLive aNoAck aLR aRecord aConn aState
  obtain ⟨events, run⟩ := ret.execution
  have last := remove_lost_resume base b ret.image ret.running ret.resume
  have whole := fetchedAppend base s a _ _ _ setup (fetchedAppend base a b _ _ _ run last)
  refine ⟨b.setPC (addr base 55), _, whole, rfl, ret.stack.trans aSP, ret.running, ret.image, ?_, ?_, ?_⟩
  · have info := ret.inactive
    rwa [aRecord, aMem] at info
  · intro address outside
    rw [← aMem]
    exact ret.preserved address outside
  · intro r lo hi
    have h1 : r ≠ 1#5 := by intro eq; subst r; revert lo; decide
    have h30 : r ≠ 30#5 := by intro eq; subst r; revert hi; decide
    exact (ret.registers r lo hi).trans (aRegs r h1 h30)

end Quic.DetectLoss.ARM64
