import Proofs.QuicPeerStreamARM64Output

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {code offset : Address}

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 232, 4, [(.write,p.output,16)]⟩,
   ⟨p.entry + 236, 4, []⟩]

theorem Publish.write (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a)) s t ∧ Epilogue a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 240 ∧ reg t 0 = 0 ∧
      bytes t.mem =
        Quic.StreamFree.Registered.written
          (Quic.StreamFree.Registered.written (bytes s.mem) a.b.output code)
          (a.b.output+8) offset := by
  obtain ⟨lo,hi,pos,align⟩ := e.geometry.answerWords
  have p58 := c.base.atPC (off := 232) c.pc
  have r58 := site58 e p58 (by rw [c.output]; exact c.base.frame.write e _ _ (.inl lo))
    (by rw [c.output]; exact c.base.frame.write e _ _ (.inl hi))
  let mid := {s with mem := s.mem.write64 a.b.output code}
  let u := opa9002ae0 s
  obtain ⟨f1,h1⟩ := store_answer e c.base.frame (t := mid) (w := code) lo rfl
  have m1 := c.base.store e lo f1 h1 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have store : u.mem = mid.mem.write64 (a.b.output+8) offset := by
    unfold u mid opa9002ae0
    rw [c.error,c.offsetEq,c.output]
  obtain ⟨f2,h2⟩ := store_answer e f1 hi store
  have m2 := m1.store e hi f2 h2 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have p59 : At a u 236 := by
    refine ⟨?_,c.base.live,f2⟩
    change s.pc+4 = _
    rw [p58.pc,BitVec.add_assoc]; rfl
  let t := opd2800000 u
  have r59 := site59 e p59
  refine ⟨t,?_,⟨f2,m2.view,m2.spill,m2.live,m2.vector,m2.thread,m2.fpsr,m2.reserved,m2.sp⟩,?_,rfl,?_⟩
  · have run := r58.append r59
    simp only [observe,c.output,List.cons_append,List.nil_append] at run
    exact run
  · change u.pc+4 = _
    rw [p59.pc,BitVec.add_assoc]; rfl
  · rw [h1] at h2; exact h2

theorem Publish.finish (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a) ++ exitLog (buffers a)) s t ∧ Done 0 a m t ∧
      wordAt (bytes t.mem) a.b.output = code ∧
      wordAt (bytes t.mem) (a.b.output+8) = offset := by
  obtain ⟨u,run,h,pc,status,mem⟩ := c.write e
  obtain ⟨t,ret,done,same⟩ := restore_exit e h pc status
  refine ⟨t,run.append ret,done,?_⟩
  rw [same,mem,wordWritten,wordPreserved _ _ _ a.b.output,wordWritten]
  · exact ⟨rfl,rfl⟩
  · exact .inr (Nat.le_of_eq e.geometry.answerWords.2.2.1.symm)

end Quic.PeerStream.ARM64
