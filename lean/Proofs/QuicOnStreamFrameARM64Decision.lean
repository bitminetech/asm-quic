import Proofs.QuicOnStreamFrameARM64Assessed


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

def decisionLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, [(.read,p.output,8)]⟩,
   ⟨p.entry + 132, 4, []⟩]

def afterCredit (a : Invocation os) : Nat :=
  if creditError a.input = 0#64 then 136 else 208

theorem decision (e : Loaded load a) (k : Assessed a s 128)
    (h : CheckedLimits a.input (bytes s.mem)) :
    ∃ t, Runs a (decisionLog (buffers a)) s t ∧ Assessed a t (afterCredit a) ∧
      bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have c := k.base
  have fit := subvalid g.answer g.answerWords.1
  have val := h.code
  have p := c.atPC k.pc
  have step := site32 e p (by
    rw [k.output,show a.b.output + 0 = a.b.output by bv_omega]
    exact Framed.read e c.frame _ _ (.inr (.inr (.inr g.answerWords.1))))
  let u := opf94002c9 s
  have atU : At a u 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have code : reg u 9 = creditError a.input := by
    change s.mem.read64 (reg s 22 + 0) = _
    rw [k.output,show a.b.output + 0 = a.b.output by bv_omega,read_word _ _ fit,val]
  let t := {u with pc := (buffers a).entry + BitVec.ofNat 64 (afterCredit a)}
  have eq : opb5000269 u = t := by
    unfold opb5000269 t afterCredit
    rw [code,atU.pc]
    by_cases z : creditError a.input = 0#64 <;> simp [z,BitVec.add_assoc]
  have run := step.append (site33 e atU)
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    rfl,k.status,k.state,k.output,k.inputAddr,k.payload,k.offset,k.stop,k.slot,k.ptr⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,k.output,
    show a.b.output + 0 = a.b.output by bv_omega] at run
  exact run

end Quic.OnStreamFrame.ARM64
