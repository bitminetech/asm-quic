import Expected.QuicConnTellContract

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

inductive Call where
  | openRoom
  | openAction
  | openConn
  | copyAddress
  | copyKey
  | lookup
  | visit
  | failRoom
  | failAction
  | closeRoom
  | closeAction
  | closeConn

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .openRoom => 0
    | .openAction => 1
    | .openConn => 2
    | .copyAddress => 3
    | .copyKey => 4
    | .lookup => 5
    | .visit => 6
    | .failRoom => 7
    | .failAction => 8
    | .closeRoom => 9
    | .closeAction => 10
    | .closeConn => 11, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .openRoom => .room
  | .openAction => .action
  | .openConn => .connHandle
  | .copyAddress => .copy
  | .copyKey => .copy
  | .lookup => .streamAt
  | .visit => .streamTell
  | .failRoom => .room
  | .failAction => .action
  | .closeRoom => .room
  | .closeAction => .action
  | .closeConn => .connHandle

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .openRoom => select 79 92 74
  | .openAction => select 134 136 104
  | .openConn => select 169 168 126
  | .copyAddress => select 225 220 174
  | .copyKey => select 262 248 206
  | .lookup => select 338 324 274
  | .visit => select 392 372 306
  | .failRoom => select 456 432 356
  | .failAction => select 509 476 386
  | .closeRoom => select 555 520 414
  | .closeAction => select 604 564 444
  | .closeConn => select 635 596 464

def next (j : Call) (p : Profile) := j.offset p + p.callLength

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

theorem coordinate (j : Call) (p : Profile) :
    (callSite (j.index p)).edge.site = (linkMap p).entry + BitVec.ofNat 64 (j.offset p) ∧
    j.offset p ∈ sites p ∧ j.next p ∈ sites p ∧ j.next p < (fetchImage p).length := by
  cases p <;> cases j <;> decide +kernel

theorem atCall (j : Call) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    (calls (j.index p)).actualCall = b.entry + BitVec.ofNat 64 (j.offset p) := by
  obtain ⟨_,site,slide⟩ := bound (j.index p)
  rw [(calls _).callIdentity,site,slide,placed.entry,l.entryIdentity,linked,
    (j.coordinate p).1,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

theorem afterCall (j : Call) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    continuation (calls (j.index p)) = b.entry + BitVec.ofNat 64 (j.next p) := by
  rw [continuation,j.atCall linked placed bound,BitVec.add_assoc,next,BitVec.ofNat_add]

end Call

end Quic.ConnTell.Registered
