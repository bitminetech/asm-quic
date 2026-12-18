import Proofs.QuicOnStreamFrameARM64Sum

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def carryLog (p : Buffers) : List Event :=
  [⟨p.entry + 52, 4, []⟩]

def highLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, []⟩]

def rangeLog (a : Invocation os) := carryLog a.b ++
  if a.input.size.stop < 2^64 then highLog a.b else []

def rangePC (a : Invocation os) :=
  if a.input.size.stop < StreamRead.streamLimit then 64 else 200

theorem choose (e : Loaded load a) (c : Prepared a s) (p : At a s 52)
    (carry : ConditionHolds .CS s.pstate = decide (2^64 ≤ a.input.size.stop)) :
    ∃ t, Runs a (rangeLog a) s t ∧ Prepared a t ∧ At a t (rangePC a) := by
  have z := c.base
  have firstStep := site13 e p
  by_cases large : 2^64 ≤ a.input.size.stop
  · have big : ¬ a.input.size.stop < StreamRead.streamLimit := by unfold StreamRead.streamLimit; omega
    let t := {s with pc := (buffers a).entry + 200}
    have eq : op540004a2 s = t := by
      unfold op540004a2 t
      rw [carry,decide_eq_true large,if_pos rfl,p.pc]
      rw [BitVec.add_assoc]; rfl
    rw [eq] at firstStep
    rw [rangeLog,if_neg (Nat.not_lt.mpr large),List.append_nil,rangePC,if_neg big]
    refine ⟨t,?_,⟨⟨z.frame,z.view,z.spill,z.live,z.vector,z.thread,z.fpsr,z.reserved,z.sp⟩,
      c.state,c.output,c.inputAddr,c.payload,c.offset,c.stop,c.arg,c.req⟩,rfl,z.live,z.frame⟩
    simpa only [carryLog,observe,p.pc] using firstStep
  have small := Nat.lt_of_not_ge large
  let u14 := {s with pc := s.pc+4}
  have eq : op540004a2 s = u14 := by
    unfold op540004a2
    rw [carry,decide_eq_false large,if_neg (by decide : false ≠ true)]
  rw [eq] at firstStep
  have p14 : At a u14 56 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u15 := opd37eff09 u14
  have r14 := site14 e p14
  have p15 : At a u15 60 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change u14.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have run := r14
  have finalStep := site15 e p15
  have bit : ((reg u15 9 == 0#64) != true) = decide (¬ a.input.size.stop < StreamRead.streamLimit) := by
    change (((reg s 24 >>> 62) == 0#64) != true) = _
    rw [c.stop]
    by_cases ok : a.input.size.stop < StreamRead.streamLimit
    · simp [(high a.input small).mpr ok,ok]
    · simp [mt (high a.input small).mp ok,ok]
  let t := {u15 with pc := (buffers a).entry + BitVec.ofNat 64 (rangePC a)}
  have finish : opb5000469 u15 = t := by
    unfold opb5000469 t rangePC
    rw [bit,p15.pc]
    by_cases ok : a.input.size.stop < StreamRead.streamLimit <;> simp [ok,BitVec.add_assoc] <;> rfl
  rw [finish] at finalStep
  refine ⟨t,?_,⟨⟨z.frame,z.view,z.spill,z.live,z.vector,z.thread,z.fpsr,z.reserved,z.sp⟩,
      c.state,c.output,c.inputAddr,c.payload,c.offset,c.stop,c.arg,c.req⟩,rfl,z.live,z.frame⟩
  have trace := firstStep.append (run.append finalStep)
  simpa only [rangeLog,if_pos small,carryLog,highLog,observe,p.pc,p14.pc,p15.pc,
    List.nil_append,List.cons_append] using trace

end Quic.OnStreamFrame.ARM64
