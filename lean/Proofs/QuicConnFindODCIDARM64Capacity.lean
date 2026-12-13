import Proofs.QuicConnFindODCIDARM64Entry
import Proofs.QuicConnFindODCIDBounds

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

theorem Prefix.thenFetched {prog target s t u a b}
    (paths : Prefix prog target s a t)
    (tail : Fetched prog target t b u) : Fetched prog target s (TraceAppend a b) u := by
  induction paths with
  | done => exact tail
  | next running notReturn loaded _ ih =>
    simp only [TraceAppend, List.cons_append, List.append_assoc]
    exact .next running notReturn loaded (ih tail)

theorem codeSize (os : OS) : (image os.profile).length = 252 := by
  cases os <;> decide +kernel

theorem readyEntry (os : OS) (load : Load os.profile) (s : Invocation) (e : Entry os load s) :
    Ready load.actualEntry (load.actualCall + 4) 0 s.cpu := by
  refine ⟨by simpa [ip] using e.pc,e.code,e.running,?_⟩
  intro i hi rt
  have bound : i < 63 := hi
  exact e.returnSeparate (4 * i) (by rw [codeSize]; omega) rt.symm

theorem capacityRead (os : OS) (load : Load os.profile) (s : Invocation) (e : Entry os load s) :
    s.cpu.mem.canRead (s.cpu.readReg64 (g 4)) 8 = true := by
  let b := buffers s.cpu
  have member : (⟨b.capacity,8⟩ : Quic.Baseline.Region) ∈ b.inputRegions s.extents := by
    simp [Buffers.inputRegions]
  have grant := e.readable _ member 0 8 (show 0 + 8 ≤ 8 by decide)
  simpa [b, buffers] using grant

theorem shortTrace (os : OS) (base : Word) (b : Buffers) (stack target : Word) :
    trace os.profile ⟨base,b,stack,target,.tooSmall⟩ =
      eventsAt base [0,1,2,57,58] [⟨.read,b.capacity,8⟩] := by
  cases os <;> rfl

theorem insufficient (os : OS) (load : Load os.profile) (s : Invocation)
    (e : Entry os load s) (small : reader.capacity s.cpu.mem (buffers s.cpu) < 32) :
    let m := registered os
    ∃ t, m.completed load s (trace os.profile (key load s)) t ∧
      m.status t = some 1 ∧ m.Output s t ∧ m.frame s t ∧ m.returned load s t := by
  let base := load.actualEntry
  let target := load.actualCall + 4
  let midpoint := cmpi (rload s.cpu 9 4 0) 9 32
  let shortState := midpoint.setPC (ip base 57)
  let final := (rwrite shortState 0 1).setPC target
  have short : (mread s.cpu 4 0).toNat < 32 := by
    have eq := sizeWord reader s.cpu.mem (buffers s.cpu).capacity
    rw [wordRead] at eq
    exact (show (mread s.cpu 4 0).toNat = reader.capacity s.cpu.mem (buffers s.cpu) from
      by simpa [mread,Read.capacity,buffers] using eq) ▸ small
  have reached := execCapacity (readyEntry os load s e) (capacityRead os load s e)
  change Prefix (program base) target s.cpu _ (midpoint.setPC
    (ip base (if (mread s.cpu 4 0).toNat < 32 then 57 else 3))) ∧
    Ready base target _ _ at reached
  rw [if_pos short] at reached
  obtain ⟨first,ready⟩ := reached
  have link : shortState.readReg64 (g 30) = target := by
    simpa [shortState,midpoint,rload,cmpi,g,State.setPC,State.setPState,State.advancePC,
      State.readReg64,State.readReg,State.writeReg64,State.writeReg,RegFile.read,RegFile.write] using e.link
  have suffix := execShortReturn ready link
  have run := first.thenFetched suffix
  have order : trace os.profile (key load s) =
      eventsAt base [0,1,2,57,58] [⟨.read,(buffers s.cpu).capacity,8⟩] := by
    change trace os.profile ⟨base,buffers s.cpu,s.cpu.sp,target,reader.path s.cpu.mem (buffers s.cpu)⟩ = _
    rw [Read.path, if_pos small]
    exact shortTrace os base _ _ _
  refine ⟨⟨final,s.extents⟩,?_,rfl,?_,?_,?_⟩
  · exact ⟨rfl,by simpa [order,eventsAt_append] using run⟩
  · have none : (reader.answer s.cpu.mem (buffers s.cpu)).2 = Option.none := by
      change (ConnFindODCID.result (reader.capacity s.cpu.mem (buffers s.cpu)) _ _ _).2 = _
      rw [ConnFindODCID.result,if_pos small]
    have noOutput : ((registered os).answer s).2 = Option.none := none
    unfold Machine.Output
    rw [noOutput]
    rfl
  · intro a _
    rfl
  · refine ⟨rfl,rfl,e.running,?_,rfl,rfl⟩
    intro i high
    have ne0 : i ≠ 0#5 := fun eq =>
      (show ¬ 19 ≤ (0#5).toNat by decide) (eq ▸ high)
    have ne9 : i ≠ 9#5 := fun eq =>
      (show ¬ 19 ≤ (9#5).toNat by decide) (eq ▸ high)
    change final.regs.read i = s.cpu.regs.read i
    simp only [final,shortState,midpoint,rwrite,rload,cmpi,g,State.setPC,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write]
    have hz : ((0 : BitVec 5) == 31#5) = false := by decide
    have hn : ((9 : BitVec 5) == 31#5) = false := by decide
    have ne0' : i ≠ (0 : BitVec 5) := ne0
    have ne9' : i ≠ (9 : BitVec 5) := ne9
    simp only [hz,hn,Bool.false_eq_true,if_false,ne0',ne9']

end Quic.ConnFindODCID.ARM64
