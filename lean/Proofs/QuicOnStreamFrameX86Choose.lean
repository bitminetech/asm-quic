import Proofs.QuicOnStreamFrameX86Sum

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem overflow_pc (e : Loaded load a) : canonical (a.b.entry + 206) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 206) (by change 206 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

def carryLog (p : Buffers) : List Event :=
  [⟨p.entry + 36, 6, []⟩]

def highLog (p : Buffers) : List Event :=
  [⟨p.entry + 42, 3, []⟩,
   ⟨p.entry + 45, 4, []⟩,
   ⟨p.entry + 49, 6, []⟩]

def rangeLog (a : Invocation os) := carryLog a.b ++
  if a.input.size.stop < 2^64 then highLog a.b else []

def rangePC (a : Invocation os) :=
  if a.input.size.stop < StreamRead.streamLimit then 55 else 206

theorem choose (e : Loaded load a) (c : Prepared a s) (p : At a s 36)
    (carry : Cc.b.eval s.flags = decide (2^64 ≤ a.input.size.stop)) :
    ∃ t, Runs a (rangeLog a) s t ∧ Prepared a t ∧ At a t (rangePC a) := by
  have z := c.base
  have firstStep := site13 e p
  by_cases large : 2^64 ≤ a.input.size.stop
  · have big : ¬ a.input.size.stop < StreamRead.streamLimit := by unfold StreamRead.streamLimit; omega
    let t := {s with rip := (buffers a).entry + 206}
    have eq : op0f82a4000000 s = t := by
      unfold op0f82a4000000 t
      rw [carry,decide_eq_true large,if_pos rfl,p.pc]
      have dst : (buffers a).entry + BitVec.ofNat 64 36 + 6 + 164 = a.b.entry+206 := by
        rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
      simp only [dst,Cpu.setRipChecked,overflow_pc e,if_true]
      all_goals rfl
    rw [eq] at firstStep
    rw [rangeLog,if_neg (Nat.not_lt.mpr large),List.append_nil,rangePC,if_neg big]
    refine ⟨t,?_,⟨⟨z.frame,z.view,z.spill,z.live,z.ambient,z.sp⟩,
      c.state,c.output,c.inputAddr,c.payload,c.stop,c.arg,c.req⟩,rfl,z.live,z.frame⟩
    simpa only [carryLog,observe,p.pc] using firstStep
  have small := Nat.lt_of_not_ge large
  let u14 := {s with rip := s.rip+6}
  have eq : op0f82a4000000 s = u14 := by
    unfold op0f82a4000000
    rw [carry,decide_eq_false large,if_neg (by decide : false ≠ true)]
  rw [eq] at firstStep
  have p14 : At a u14 42 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u15 := op4889d8 u14
  have r14 := site14 e p14
  have p15 : At a u15 45 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change u14.rip + 3 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op48c1e83e u15
  have r15 := site15 e p15
  have p16 : At a u16 49 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.rip + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have run := r14.append (r15)
  have finalStep := site16 e p16
  have bit : Cc.ne.eval u16.flags = decide (¬ a.input.size.stop < StreamRead.streamLimit) := by
    unfold u16 op48c1e83e
    dsimp only
    rw [shifted]
    have ptr : u15.regs.rax = stop a.input := c.stop
    simp only [ptr,ne_eq,high a.input small]
  let t := {u16 with rip := (buffers a).entry + BitVec.ofNat 64 (rangePC a)}
  have finish : op0f8597000000 u16 = t := by
    unfold op0f8597000000 t rangePC
    rw [bit,p16.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 49 + 6 + 151 = a.b.entry+206 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,overflow_pc e,if_true]
    by_cases ok : a.input.size.stop < StreamRead.streamLimit <;> simp [ok,BitVec.add_assoc] <;> rfl
  rw [finish] at finalStep
  refine ⟨t,?_,⟨⟨z.frame,z.view,z.spill,z.live,z.ambient,z.sp⟩,
      c.state,c.output,c.inputAddr,c.payload,c.stop,c.arg,c.req⟩,rfl,z.live,z.frame⟩
  have trace := firstStep.append (run.append finalStep)
  simpa only [rangeLog,if_pos small,carryLog,highLog,observe,p.pc,p14.pc,p15.pc,p16.pc,
    List.nil_append,List.cons_append] using trace

end Quic.OnStreamFrame.X86_64
