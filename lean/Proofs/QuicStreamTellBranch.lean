import Expected.QuicStreamTellContract

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

inductive Call where
  | openRoom
  | openAction
  | openStream
  | openConn
  | dataRoom
  | dataAction
  | dataStream
  | moveData
  | releaseBlock
  | finRoom
  | finAction
  | finStream
  | resetRoom
  | resetAction
  | resetStream
  | ackRoom
  | ackAction
  | ackStream
  | credit
  | release

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .openRoom => 0
    | .openAction => 1
    | .openStream => 2
    | .openConn => 3
    | .dataRoom => 4
    | .dataAction => 5
    | .dataStream => 6
    | .moveData => 7
    | .releaseBlock => 8
    | .finRoom => 9
    | .finAction => 10
    | .finStream => 11
    | .resetRoom => 12
    | .resetAction => 13
    | .resetStream => 14
    | .ackRoom => 15
    | .ackAction => 16
    | .ackStream => 17
    | .credit => 18
    | .release => 19, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .openRoom => .room
  | .openAction => .action
  | .openStream => .streamHandle
  | .openConn => .connHandle
  | .dataRoom => .room
  | .dataAction => .action
  | .dataStream => .streamHandle
  | .moveData => .copy
  | .releaseBlock => .heapFree
  | .finRoom => .room
  | .finAction => .action
  | .finStream => .streamHandle
  | .resetRoom => .room
  | .resetAction => .action
  | .resetStream => .streamHandle
  | .ackRoom => .room
  | .ackAction => .action
  | .ackStream => .streamHandle
  | .credit => .credit
  | .release => .release

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .openRoom => select 86 112 90
  | .openAction => select 139 156 120
  | .openStream => select 175 188 142
  | .openConn => select 191 204 154
  | .dataRoom => select 270 280 220
  | .dataAction => select 351 348 268
  | .dataStream => select 388 380 290
  | .moveData => select 420 404 310
  | .releaseBlock => select 480 468 366
  | .finRoom => select 570 572 456
  | .finAction => select 623 616 482
  | .finStream => select 659 648 504
  | .resetRoom => select 695 692 544
  | .resetAction => select 748 736 574
  | .resetStream => select 784 768 596
  | .ackRoom => select 846 824 644
  | .ackAction => select 899 868 674
  | .ackStream => select 935 900 694
  | .credit => select 976 936 726
  | .release => select 1113 1052 854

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

end Quic.StreamTell.Registered
