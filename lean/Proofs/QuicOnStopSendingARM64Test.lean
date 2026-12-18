import Proofs.QuicOnStopSendingARM64Return
import Proofs.QuicOnStopSendingSlot
import Proofs.QuicRxLimitsARM64Flags


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def checkLog (p : Buffers) : List Event :=
  [⟨p.entry + 36, 4, [ (.read,p.output+8,8)]⟩,
   ⟨p.entry + 40, 4, []⟩]

structure Tested (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  errorCode : reg s 21 = BitVec.ofNat 64 a.input.errorCode.val
  slot : reg s 9 = selected a.input

def destination (a : Invocation os) := if (resolved a.input).offset = 0 then 104 else 44

theorem test (e : Loaded load a) (r : Resumed a s) (h : Resolved a s) :
    ∃ t, Runs a (checkLog (buffers a)) s t ∧ Tested a t (destination a) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have fit : (a.b.output+8).toNat + 8 ≤ 2^64 := subvalid g.answer g.answerWords.2.1
  have zero : selected a.input = 0#64 ↔ (resolved a.input).offset = 0 := selected_zero a.input g
  have val : wordAt (bytes s.mem) (a.b.output+8) = selected a.input := h.offset
  have c := r.base
  have p := c.atPC r.pc
  have step := site9 e p (by rw [r.output]; exact Framed.read e c.frame _ _ (.inr (.inr (.inr g.answerWords.2.1))))
  let u := opf9400689 s
  have atU : At a u 40 := ⟨by change s.pc+4 = _; rw [p.pc,BitVec.add_assoc]; rfl,c.live,c.frame⟩
  have slot : reg u 9 = selected a.input := by
    change s.mem.read64 (reg s 20 + 8) = _
    rw [r.output,read_word _ _ fit,val]
  let t := {u with pc := (buffers a).entry + BitVec.ofNat 64 (destination a)}
  have eq : opb4000209 u = t := by
    unfold opb4000209 t destination
    rw [slot,atU.pc]
    simp only [beq_iff_eq,zero,BitVec.add_assoc]
    by_cases z : (resolved a.input).offset = 0 <;> simp only [z,if_true,if_false] <;> rfl
  have run := step.append (site10 e atU)
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
    rfl,r.status,r.state,r.output,r.errorCode,slot⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,r.output] at run
  exact run

end Quic.OnStopSending.ARM64
