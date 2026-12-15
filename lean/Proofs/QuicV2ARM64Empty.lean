import Requirements.QuicV2ARM64Empty
import Proofs.QuicV2ARM64Reject

namespace Quic.V2.ARM64
open Arm64

private theorem fetchedAt {base : Word} {s q t u : State} {event : Quic.Vget.TraceEvent}
    {events : List Quic.Vget.TraceEvent} (e : RejectEntry base s) (i : Fin words.length)
    {instruction : Instr} (decodeWord : decode words[i.val] = some instruction)
    (memory : q.mem = s.mem) (running : q.status = .Running)
    (pc : q.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observeReturn q instruction = event)
    (step : (program base).evalInst instruction q = t)
    (tail : FetchedReturn (program base) t events u) :
    FetchedReturn (program base) q (event :: events) u := by
  rw [← seen]
  apply FetchedReturn.next running ?_ step tail
  obtain ⟨aligned, executable, word⟩ := e.image i
  rw [memory, pc]
  simp only [program, Program.fetchMem, aligned, executable, word, decodeWord, Bool.not_true]
  rfl

theorem empty_reject_fetched : EmptyExpected := by
  intro base s e pc
  let s1 := s
  let s2 := (s1.writeReg64 (.gpr 0) 0).advancePC
  let s3 := (s2.writeReg64 (.gpr 1) 0).advancePC
  let s4 := s3.setPC (base + 196)
  let s5 := (s4.writeReg64 (.gpr 0) 2).advancePC
  have step2 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s1 = s2 := rfl
  have step3 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 1) 0 0) s2 = s3 := rfl
  have step4 : (program base).evalInst (.cbz .W64 false (.gpr 0) 24) s3 = s4 := by
    have zero : s3.readReg64 (.gpr 0#5) = 0#64 := by
      simp [s3, s2, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    change (if s3.readReg64 (.gpr 0#5) == 0#64 then s3.setPC (s3.pc + 24#64) else s3.advancePC) = s4
    rw [zero]
    simp [s4, s3, s2, s1, pc, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
  have step5 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) s4 = s5 := rfl
  have pc5 : s5.pc = base + 200 := by
    simp [s5, s4, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
  obtain ⟨u, stable, trace, result⟩ := epilogue_fetched base s5 ⟨e.running, e.stackAligned, e.image, e.saves⟩ pc5
  refine ⟨u, stable, ?_, ?_⟩
  · unfold emptyTrace
    refine fetchedAt e ⟨41, by decide⟩ (by decide +kernel) rfl e.running pc
      (by simp [observeReturn, Quic.Vget.ARM64.observeStep, pc]) step2 ?_
    refine fetchedAt e ⟨42, by decide⟩ (by decide +kernel) rfl e.running (by simp [s2, s1, pc, State.advancePC, State.writeReg64, BitVec.add_assoc]) ?_ step3 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s2, s1, pc, State.advancePC, State.writeReg64, BitVec.add_assoc]
    refine fetchedAt e ⟨43, by decide⟩ (by decide +kernel) rfl e.running (by simp [s3, s2, s1, pc, State.advancePC, State.writeReg64, BitVec.add_assoc]) ?_ step4 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s3, s2, s1, pc, State.advancePC, State.writeReg64, BitVec.add_assoc]
    exact fetchedAt e ⟨49, by decide⟩ (by decide +kernel) rfl e.running rfl rfl step5 trace
  · exact result

#print axioms empty_reject_fetched

end Quic.V2.ARM64
