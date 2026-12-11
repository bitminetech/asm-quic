import Requirements.QuicCCAckedRFCARM64
import Proofs.QuicCCAckedARM64

namespace Quic.CCAckedRFC.ARM64

open Arm64 Quic.CCAcked

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private def instr (i : Fin gate.length) : Instr :=
  (decode gate[i.val]).getD (.ret (.gpr 30))

private theorem decoded (i : Fin gate.length) : decode gate[i.val] = some (instr i) := by
  decide +revert +kernel

private theorem gateFetch (base : Word) (s : State) (e : Entry base s) (m : Memory)
    (mem : m = s.mem) (i : Fin gate.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) = some (instr i) := by
  obtain ⟨a, x, word⟩ := e.gateImage i
  simp only [program, Program.fetchMem, a, mem, x, word, decoded, Bool.not_true]
  rfl

private theorem tailFetched (base : Word) {s t : State} {ev : List CCAcked.TraceEvent}
    (h : CCAcked.ARM64.Fetched (CCAcked.ARM64.program (bodyBase base)) s ev t) :
    CCAcked.ARM64.Fetched (program base) s ev t := by
  induction h with
  | done s => exact .done s
  | next running fetched _ ih => exact .next running fetched ih

private def loaded (base : Word) (s : State) : State :=
  (s.writeReg64 (.gpr 3) (underused s)).setPC (relativeAddress base 4)

private def continued (base : Word) (s : State) : State := (loaded base s).setPC (bodyBase base)

private def stopping (base : Word) (s : State) : State := (loaded base s).setPC (relativeAddress base 8)

private def cleared (base : Word) (s : State) : State :=
  ((stopping base s).writeReg64 (.gpr 0) 0).setPC (relativeAddress base 12)

private def returned (base : Word) (s : State) : State :=
  (cleared base s).setPC (s.readReg64 (.gpr 30))

private theorem execLoad (base : Word) (s : State) (e : Entry base s) :
    (program base).evalInst (instr ⟨0, by decide⟩) s = loaded base s := by
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 3) 0)) s = _
  have read := e.readFlag
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, underusedPtr, underused, read, e.pc, loaded,
    State.writeReg, State.advancePC, State.setPC, State.writeReg64, relativeAddress] at *

private theorem execBranch (base : Word) (s : State) :
    (program base).evalInst (instr ⟨1, by decide⟩) (loaded base s) =
      if underused s = 0#64 then continued base s else stopping base s := by
  change (program base).evalInst (.cbz .W64 false (.gpr 3) 12) (loaded base s) = _
  simp [Program.evalInst, execInstWithSvc, State.readReg, continued, stopping,
    State.advancePC, State.setPC, loaded, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, relativeAddress, bodyBase, BitVec.add_assoc]

private theorem execClear (base : Word) (s : State) :
    (program base).evalInst (instr ⟨2, by decide⟩) (stopping base s) = cleared base s := by
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (stopping base s) = _
  simp [Program.evalInst, execInstWithSvc, State.writeReg, State.advancePC, State.setPC, stopping,
    loaded, cleared, State.writeReg64, relativeAddress, BitVec.add_assoc]

private theorem execReturn (base : Word) (s : State) :
    (program base).evalInst (instr ⟨3, by decide⟩) (cleared base s) = returned base s := by
  change (cleared base s).setPC ((cleared base s).readReg64 (.gpr 30)) = _
  simp [returned, cleared, stopping, loaded, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

private theorem resumedEntry (base : Word) (s : State) (e : Entry base s) :
    CCAcked.ARM64.Entry (bodyBase base) (continued base s) := by
  have old := e.body
  cases old
  constructor <;>
    try assumption
  all_goals simp_all [continued, loaded, CCAcked.ARM64.cc, CCAcked.ARM64.sentPtr,
      CCAcked.ARM64.sizePtr, State.setPC]

private theorem contract : Contract := by
  intro base s e
  have run : s.status = .Running := e.body.running
  have appendGate {t : State} {events : List CCAcked.TraceEvent}
      (h : CCAcked.ARM64.Fetched (program base)
        (if underused s = 0#64 then continued base s else stopping base s) events t) :
      CCAcked.ARM64.Fetched (program base) s
        ([(base, some (underusedPtr s, 8), none), (relativeAddress base 4, none, none)] ++ events) t := by
    rw [← execBranch base s] at h
    have head2 : CCAcked.ARM64.observe (loaded base s) (instr ⟨1, by decide⟩) =
        (relativeAddress base 4, none, none) := rfl
    have h₂ := CCAcked.ARM64.Fetched.next (show (loaded base s).status = .Running from run)
      (gateFetch base s e _ rfl ⟨1, by decide⟩) h
    rw [head2, ← execLoad base s e] at h₂
    have pc : s.pc = relativeAddress base (4 * (⟨0, by decide⟩ : Fin gate.length).val) := by
      simpa [relativeAddress] using e.pc
    have h₁ := CCAcked.ARM64.Fetched.next run (pc ▸ gateFetch base s e _ rfl ⟨0, by decide⟩) h₂
    have head1 : CCAcked.ARM64.observe s (instr ⟨0, by decide⟩) =
        (base, some (underusedPtr s, 8), none) := by
      change (s.pc, some (underusedPtr s + 0, 8), none) = _
      simp [e.pc]
    simpa only [head1, List.cons_append, List.nil_append] using h₁
  by_cases h : underused s = 0#64
  · have regular : underused s = 0 := h
    obtain ⟨t, steps, mem, ret, bound⟩ :=
      CCAcked.ARM64.quic_cc_acked.equal.callingConvention _ _ (resumedEntry base s e)
    have eqs :
        CCAcked.ARM64.cc (continued base s) = CCAcked.ARM64.cc s ∧
        CCAcked.ARM64.sentPtr (continued base s) = CCAcked.ARM64.sentPtr s ∧
        CCAcked.ARM64.sizePtr (continued base s) = CCAcked.ARM64.sizePtr s := by
      simp [CCAcked.ARM64.cc, CCAcked.ARM64.sentPtr, CCAcked.ARM64.sizePtr,
        continued, loaded, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    obtain ⟨ccEq, sentPtrEq, sizePtrEq⟩ := eqs
    have beforeEq : CCAcked.ARM64.before (continued base s) = CCAcked.ARM64.before s := by
      simp only [CCAcked.ARM64.before, ccEq]; rfl
    have sentEq : CCAcked.ARM64.sent (continued base s) = CCAcked.ARM64.sent s := by
      simp only [CCAcked.ARM64.sent, sentPtrEq]; rfl
    have sizeEq : CCAcked.ARM64.ackedSize (continued base s) = CCAcked.ARM64.ackedSize s := by
      simp only [CCAcked.ARM64.ackedSize, sizePtrEq]; rfl
    have traceEq : CCAcked.ARM64.expectedTrace (bodyBase base) (continued base s) =
        CCAcked.ARM64.expectedTrace (bodyBase base) s := by
      unfold CCAcked.ARM64.expectedTrace
      rw [ccEq, sentPtrEq, sizePtrEq, beforeEq, sentEq, sizeEq]
    rw [traceEq] at steps bound
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simpa only [expectedTrace, if_pos h] using appendGate (by rw [if_pos h]; exact tailFetched base steps)
    · simpa only [referenceMemory, if_pos h, CCAcked.ARM64.referenceMemory, ccEq,
        beforeEq, sentEq, sizeEq] using mem
    · obtain ⟨pc, sp, running, status, regs, ambient⟩ := ret
      have stable (r : BitVec 5) (different : r ≠ 3#5) :
          (continued base s).regs.read r = s.regs.read r := by
        simp [continued, loaded, State.setPC, State.writeReg64, RegFile.read, RegFile.write, different]
      refine ⟨?_, sp, running, ?_, ?_, ambient⟩
      · exact pc.trans (stable 30 (by decide))
      · simpa only [transition, if_pos regular, beforeEq, sentEq, sizeEq] using status
      · intro r hr
        exact (regs r hr).trans (stable r (by intro eq; rw [eq] at hr; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr))
    · simp [expectedTrace, h]; omega
  · have suppressed : underused s ≠ 0 := h
    let u := returned base s
    have step4 : CCAcked.ARM64.Fetched (program base) (cleared base s)
        [(relativeAddress base 12, none, none)] u := by
      dsimp only [u]
      rw [← execReturn base s]
      have f : (program base).fetchMem (cleared base s).mem (cleared base s).pc =
          some (instr ⟨3, by decide⟩) := gateFetch base s e _ rfl ⟨3, by decide⟩
      exact CCAcked.ARM64.Fetched.next (s := cleared base s) (i := instr ⟨3, by decide⟩)
        (trace := []) run f (.done _)
    have step3 : CCAcked.ARM64.Fetched (program base) (stopping base s)
        [(relativeAddress base 8, none, none), (relativeAddress base 12, none, none)] u := by
      rw [← execClear base s] at step4
      have f : (program base).fetchMem (stopping base s).mem (stopping base s).pc =
          some (instr ⟨2, by decide⟩) := gateFetch base s e _ rfl ⟨2, by decide⟩
      exact CCAcked.ARM64.Fetched.next (s := stopping base s) (i := instr ⟨2, by decide⟩)
        run f step4
    refine ⟨u, ?_, ?_, ?_, by simp [expectedTrace, h]⟩
    · simpa only [expectedTrace, if_neg h] using appendGate (by rw [if_neg h]; exact step3)
    · simp [referenceMemory, h]; rfl
    · refine ⟨rfl, rfl, run, ?_, ?_, rfl⟩
      · rw [show (transition (CCAcked.ARM64.before s) (CCAcked.ARM64.sent s)
            (CCAcked.ARM64.ackedSize s) (underused s)).status = 0 by
            simp only [transition, if_neg suppressed]]
        simp [u, returned, cleared, stopping, loaded, State.setPC, State.writeReg64, State.readReg64,
          RegFile.read, RegFile.write, CCAcked.ARM64.cc]
      · intro r hr
        have n0 : r ≠ 0#5 := by intro eq; rw [eq] at hr; exact (by decide : ¬ 7 ≤ (0#5).toNat) hr
        have n3 : r ≠ 3#5 := by intro eq; rw [eq] at hr; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
        simp [u, returned, cleared, stopping, loaded, State.setPC, State.writeReg64, RegFile.read, RegFile.write, n0, n3]

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact contract

#print axioms quic_cc_acked.equal

end Quic.CCAckedRFC.ARM64
