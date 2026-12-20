import Proofs.QuicStreamFrameReadWord

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

/-- Distinguish the two variable-width stores even though they share a target. -/
inductive Call where
  | gate
  | streamID
  | streamOffset
  | dataSize
  | reader
  | addRef
  | elicit

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .gate => 0
    | .streamID => 1
    | .streamOffset => 2
    | .dataSize => 3
    | .reader => 4
    | .addRef => 5
    | .elicit => 6, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .gate => .admission
  | .streamID => .varint
  | .streamOffset => .varint
  | .dataSize => .length
  | .reader => .payload
  | .addRef => .append
  | .elicit => .mark

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem present (j : Call) (p : Profile) : used p j.kind := by
  unfold used
  exact List.mem_map.mpr ⟨callSite (j.index p),List.get_mem _ _,by cases j <;> cases p <;> rfl⟩

theorem target (j : Call) (placed : Located l calls b) :
    b.child j.kind = (calls (j.index p)).actualEntry := by
  have h := placed.child (j.index p)
  rw [show (callSite (j.index p)).kind = j.kind by cases j <;> cases p <;> rfl] at h
  exact h

theorem relocate (j : Call) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) {delta : Address}
    (encoded : (linkMap p).entry + delta = (callSite (j.index p)).entry) :
    b.entry + delta = b.child j.kind := by
  obtain ⟨entry,_,slide⟩ := bound (j.index p)
  rw [j.target placed,placed.entry,l.entryIdentity,linked,(calls _).entryIdentity,entry,slide,
    BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,encoded]

theorem resumed (j : Call) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) {next : Nat}
    (encoded : (linkMap p).entry + BitVec.ofNat 64 next =
      (callSite (j.index p)).edge.site + BitVec.ofNat 64 p.callLength) :
    b.entry + BitVec.ofNat 64 next = continuation (calls (j.index p)) := by
  obtain ⟨_,site,slide⟩ := bound (j.index p)
  rw [continuation,(calls _).callIdentity,site,slide,placed.entry,l.entryIdentity,linked,
    BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,encoded,
    BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

end Call

end Quic.StreamFrame.Registered
