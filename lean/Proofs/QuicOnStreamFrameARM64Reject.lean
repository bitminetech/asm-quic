import Proofs.QuicOnStreamFrameReject
import Proofs.QuicOnStreamFrameARM64Finish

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


theorem answerStore {v w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8) (h : t.mem = s.mem.write64 v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  refine ⟨?_,by rw [h]; exact store8_bytes _ _ _ (subvalid e.geometry.answer ok)⟩
  apply f.extend
  rw [h]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl ok) hi)

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, [(.write, p.output, 16)]⟩]

theorem reject (e : Loaded load a) (k : Prepared a s) (p : At a s 200)
    (o : Owned a.input) (large : ¬ a.input.size.stop < StreamRead.streamLimit) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Exiting a t ∧ Published o (bytes t.mem) := by
  have c := k.base
  have g := e.geometry
  have words := rejectWords o g large c.view
  have sp := rejectSaved g (fun i hi => (save_cell e i hi).read) c.spill

  let u := opd2800069 s
  have next : At a u 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc+4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  have out : reg u 22 = a.b.output := k.output
  have step := site51 e next
    (by rw [out]; exact Framed.write e c.frame _ _ (.inl g.answerWords.1))
    (by rw [out]; exact Framed.write e c.frame _ _ (.inl g.answerWords.2.1))
  let mid := {u with mem := u.mem.write64 a.b.output 3}
  let t := opa9007ec9 u
  obtain ⟨fm,m⟩ := answerStore e next.frame (t := mid) (w := 3) g.answerWords.1 rfl
  obtain ⟨ft,n⟩ := answerStore e fm (t := t) (w := 0) g.answerWords.2.1 (by
    unfold t opa9007ec9
    dsimp only
    rw [out]; rfl)
  have eq : bytes t.mem = rejected a.b (bytes s.mem) := by rw [n,m]; rfl
  rw [← eq] at sp words
  refine ⟨t,?_,⟨⟨ft,fun _ _ => rfl,sp,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,?_⟩,words⟩
  · have path := (site50 e p).append step
    simp only [observe,out,List.cons_append,List.nil_append] at path
    exact path
  · change u.pc+4 = _
    rw [next.pc,BitVec.add_assoc]; rfl

end Quic.OnStreamFrame.ARM64
