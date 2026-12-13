import Proofs.QuicDropSpaceRecordsARM64Fetch
import Proofs.QuicRecordAtARM64
import Proofs.QuicRingTidyARM64
import Expected.QuicSpaceARM64

namespace Quic.DropSpaceRecords.ARM64

open Arm64
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private abbrev recordWords := Quic.RecordAt.ARM64.words
private abbrev tidyWords := Quic.RingTidy.ARM64.words
private abbrev spaceWords := Quic.Space.ARM64.words

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

theorem linkedCalleeBodies (os : OS) :
    words (Linked.recordAt os.profile) = recordWords ∧
    words (Linked.ringTidy os.profile) = tidyWords ∧
    words (Linked.space os.profile) = spaceWords := by
  cases os <;> decide +kernel

/-- Linker-relative call targets are invariant under the platform slide. -/
theorem linkedCalleeDisplacements (os : OS) :
    (Linked.recordAt os.profile).entry + 720 = (Linked.retirement os.profile).entry ∧
    (Linked.ringTidy os.profile).entry + 80 = (Linked.retirement os.profile).entry ∧
    (Linked.space os.profile).entry + 2816 = (Linked.retirement os.profile).entry := by
  cases os <;> decide +kernel

theorem nestedBLs :
    code 20 = .bl (-720 - 80) ∧ code 45 = .bl (-2816 - 180) ∧
    code 54 = .bl (-80 - 216) := by decide +kernel

theorem branchLink (base : Word) (s : State) (i : Fin body.length) (disp : Word)
    (opcode : code i.val = .bl disp) (pc : s.pc = addr base i.val)
    (running : s.status = .Running) (image : ImageAt base s.mem body) :
    Fetched s [.fetch (addr base i.val)]
      ((s.writeReg64 .lr (addr base (i.val + 1))).setPC (addr base i.val + disp)) := by
  apply (show ∀ trace, trace = [.fetch (addr base i.val)] →
      Fetched s trace _ → Fetched s [.fetch (addr base i.val)] _ from
    fun _ eq run => eq ▸ run) (observe s (code i.val))
  · simp [opcode, observe, pc]
  · apply stepAt i pc running image
    rw [opcode]
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + disp) = _
    rw [pc, nextAddr]

def instructionCount (trace : List Event) : Nat :=
  (trace.filter fun e => match e with | .fetch .. => true | _ => false).length

private theorem observe_count (s : State) (i : Instr) :
    instructionCount (observe s i) = 1 := by
  simp [instructionCount, observe]
  split <;> simp

private theorem recordFetched (base : Word) (s t : State) (n : Nat)
    (steps : Quic.RecordAt.ARM64.CountedSteps (Quic.RecordAt.ARM64.program base) n s t)
    (running : t.status = .Running) :
    ∃ trace, Fetched s trace t ∧
      (trace.filter (fun e => match e with | .fetch .. => true | _ => false)).length = n := by
  induction steps with
  | zero => exact ⟨[], .done _, rfl⟩
  | next step remaining ih =>
    cases step with
    | exec live fetch =>
      obtain ⟨trace, fetched, count⟩ := ih running
      refine ⟨_, .step live fetch fetched, ?_⟩
      simp [observe, List.filter_append, count]
      split <;> simp <;> omega
    | halt_unmapped =>
      cases remaining with
      | zero => simp at running
      | next stopped _ => cases stopped <;> contradiction
    | extern _ unavailable _ _ => change none = some _ at unavailable; contradiction
    | extern_fault _ unavailable _ => change none = some _ at unavailable; contradiction

theorem recordAt (base : Word) (s : State) (e : Quic.RecordAt.ARM64.EqualEntry (base - 720) s) :
    ∃ trace t, Fetched s trace t ∧
      (trace.filter (fun ev => match ev with | .fetch .. => true | _ => false)).length = 12 ∧
      t.pc = reg s 30 ∧ t.mem = s.mem.write64 (reg s 2) (Quic.RecordAt.ARM64.referenceValue s) ∧
      t.sp = s.sp ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → reg t r = reg s r := by
  let callee := base - 720
  let t := Quic.RecordAt.ARM64.executeDecoded callee s
  obtain ⟨status, ret, sp, live, regs, _⟩ := Quic.RecordAt.ARM64.callGuarantee callee s e
  have mem := (Quic.RecordAt.ARM64.exactEffect callee s e).1
  obtain ⟨trace, run, count⟩ :=
    recordFetched callee s t 12 (Quic.RecordAt.ARM64.fetchedSteps callee s e) live
  refine ⟨trace, t, run, count, ret, mem, sp, live, status, ?_⟩
  intro r h0 h3 h4
  simp only [reg, State.readReg64]
  rw [show t.regs.read r = s.regs.read r from regs r h0 h3 h4]

private theorem tidyFetched (base : Word) (s t : State)
    (trace : List Quic.RingTidy.ARM64.TraceEvent)
    (run : Quic.RingTidy.ARM64.Fetched (Quic.RingTidy.ARM64.program base) trace s t) :
    ∃ events, Fetched s events t ∧ instructionCount events = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | next running fetch effect remaining ih =>
    obtain ⟨events, fetched, count⟩ := ih
    subst effect
    rename_i tail current final instruction
    refine ⟨_, .step running fetch fetched, ?_⟩
    simp only [instructionCount, List.filter_append, List.length_append, List.length_cons] at *
    have one := observe_count current instruction
    unfold instructionCount at one
    omega

theorem ringTidy (base : Word) (s : State) (e : Quic.RingTidy.ARM64.ExecutionEntry (base - 80) s) :
    ∃ trace t, Fetched s trace t ∧
      instructionCount trace ≤ 11 * (Quic.RingTidy.ARM64.word s 16).toNat + 13 ∧
      t.pc = reg s 30 ∧ t.mem = Quic.RingTidy.ARM64.referenceMemory s ∧
      t.sp = s.sp ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r) ∧
      t.vregs = s.vregs ∧ t.trace = s.trace := by
  obtain ⟨events, t, run, ret, live, status, memory, sp, regs, vector, trace, bound, _, _⟩ :=
    Quic.RingTidy.ARM64.execution (base - 80) s e
  obtain ⟨lifted, fetched, count⟩ := tidyFetched (base - 80) s t events run
  exact ⟨lifted, t, fetched, count ▸ bound, ret, memory, sp, live, status, regs, vector, trace⟩

end Quic.DropSpaceRecords.ARM64
