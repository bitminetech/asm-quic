import Proofs.QuicFrameStreamPublish
import Proofs.QuicFrameStreamARM64Resumed

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem answerStore {v w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8) (h : t.mem = s.mem.write64 v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  refine ⟨?_,by rw [h]; exact store8_bytes _ _ _ (subvalid e.geometry.answer ok)⟩
  apply f.extend
  rw [h]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl ok) hi)

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, [(.write, p.output + 8, 8)]⟩,
   ⟨p.entry + 232, 4, []⟩]

theorem publishResult (e : Loaded load a) {h : Header} {o : Owned a.input} (d : Resumed a h s)
    (ok : decoded a.input = some h) (answer : Answer o (bytes s.mem)) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (bytes t.mem) t ∧
      At a t 240 ∧ reg t 0 = 0 ∧ Published o (bytes t.mem) := by
  have c := d.base
  have g := e.geometry
  have words := publishWords g ok answer
  have sp := publishSaved g (fun i hi => (save_cell e i hi).read) c.spill h
  have p : At a s 228 := c.atPC d.pc
  let u := opf90006b7 s
  have run := site57 e p (by rw [d.output]; exact Framed.write e c.frame _ _ (.inl g.answerWords.2.1))
  obtain ⟨frame,mem⟩ := answerStore e c.frame (t := u) (w := BitVec.ofNat 64 h.next)
    g.answerWords.2.1 (by unfold u opf90006b7; dsimp only; rw [d.output,d.next])
  change bytes u.mem = publish a.b h (bytes s.mem) at mem
  rw [← mem] at words sp
  have pu : At a u 232 := by
    refine ⟨?_,c.live,frame⟩
    change s.pc+4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  have path := run.append (site58 e pu)
  let t := op14000002 u
  refine ⟨t,?_,⟨frame,fun _ _ => rfl,sp,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.x25,c.x26,c.x27,c.x28,c.sp⟩,⟨?_,c.live,frame⟩,d.status,words⟩
  · simp only [observe,d.output,List.cons_append,List.nil_append] at path
    exact path
  · change u.pc+8 = _
    rw [pu.pc,BitVec.add_assoc]; rfl

end Quic.FrameStream.ARM64
