import Proofs.QuicOnStreamFrameSafe

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (Spill written wordAt wordWritten wordPreserved submem)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {r : Resources b m}

structure Published (o : Owned r) (t : Bytes) : Prop where
  arena : Outcome o (view t b.state)
  code : wordAt t b.output = BitVec.ofNat 64 (expected o).error
  slot : wordAt t (b.output+8) = BitVec.ofNat 64 (expected o).offset

def rejected (b : Buffers) (mem : Bytes) := written (written mem b.output 3) (b.output+8) 0

theorem rejectWords (o : Owned r) (g : Geometry p b) (large : ¬ r.size.stop < StreamRead.streamLimit)
    (v : View b mem m) : Published o (rejected b mem) := by
  have eq : expected o = ⟨view m b.state,3,0⟩ := by rw [expected,reference,if_neg large]
  constructor
  · unfold Outcome
    rw [eq]
    apply View.agree _ g
    intro x h
    have away : ¬ b.answer.Contains x :=
      fun bad => h.elim (fun a => g.eventApart (by simp) x a bad) (fun a => g.stateApart (by simp) x a bad)
    unfold rejected written Write.apply
    dsimp only
    rw [if_neg,if_neg]
    · exact v x h
    · exact fun hit => away (submem g.answerWords.1 hit)
    · exact fun hit => away (submem g.answerWords.2.1 hit)
  · have next := g.answerWords.2.2.1
    rw [rejected,eq,wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]
    rfl
  · rw [rejected,wordWritten,eq]; rfl

theorem rejectSaved {base : Address} {saved : List Address} (g : Geometry p b)
    (cell : ∀ i < saved.length, inside (b.stack p) (base + BitVec.ofNat 64 (8*i)) 8)
    (spill : Spill base saved mem) : Spill base saved (rejected b mem) := by
  intro i hi
  have dis := g.answerApart (r := b.stack p) (by simp)
  rw [rejected,wordPreserved _ _ _ _ (apartWords dis g.answerWords.2.1 (cell i hi)),
    wordPreserved _ _ _ _ (apartWords dis g.answerWords.1 (cell i hi)),spill i hi]

end Quic.OnStreamFrame.Registered
