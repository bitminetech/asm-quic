import Proofs.QuicOnStreamFrameReject
import Proofs.QuicOnStreamFrameX86Finish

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


theorem answerStore {v w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8) (h : t.mem = s.mem.writeSize .q v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  refine ⟨?_,by rw [h]; exact store8_bytes _ _ _ (subvalid e.geometry.answer ok)⟩
  apply f.extend
  rw [h]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl ok) hi)

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 206, 7, [(.write, p.output, 8)]⟩,
   ⟨p.entry + 213, 8, [(.write, p.output + 8, 8)]⟩]

theorem reject (e : Loaded load a) (k : Prepared a s) (p : At a s 206)
    (o : Owned a.input) (large : ¬ a.input.size.stop < StreamRead.streamLimit) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Exiting a t ∧ Published o (bytes t.mem) := by
  have c := k.base
  have g := e.geometry
  have words := rejectWords o g large c.view
  have sp := rejectSaved g (fun i hi => (save_cell e i hi).read) c.spill

  let u := op49c70603000000 s
  let t := op49c7460800000000 u
  obtain ⟨fu,m⟩ := answerStore e c.frame (t := u) (w := 3) g.answerWords.1 (by
    unfold u op49c70603000000
    dsimp only
    rw [k.output,show a.b.output + 0 = a.b.output by bv_omega])
  have next : At a u 213 := by
    refine ⟨?_,c.live,fu⟩
    change s.rip+7 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  have out : u.regs.r14 = a.b.output := k.output
  obtain ⟨ft,n⟩ := answerStore e fu (t := t) (w := 0) g.answerWords.2.1 (by
    unfold t op49c7460800000000
    dsimp only
    rw [out])
  have eq : bytes t.mem = rejected a.b (bytes s.mem) := by rw [n,m]; rfl
  rw [← eq] at sp words
  refine ⟨t,?_,⟨⟨ft,fun _ _ => rfl,sp,c.live,c.ambient,c.sp⟩,?_⟩,words⟩
  · have path := (site54 e p).append (site55 e next)
    change Runs a ([observe s _] ++ [observe u _]) s t at path
    simp only [observe,p.pc,next.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
      k.output,out,show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x,
      Bool.false_eq_true,if_false] at path
    exact path
  · change u.rip+8 = _
    rw [next.pc,BitVec.add_assoc]; rfl

end Quic.OnStreamFrame.X86_64
