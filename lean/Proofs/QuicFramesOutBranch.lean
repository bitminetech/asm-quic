import Expected.QuicFramesOutContract

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

/-- Each call has its own site, including repeated visits to a shared helper. -/
inductive Call where
  | pending
  | ack
  | closeValue
  | appSpace
  | handshakeSpace
  | cryptoGate
  | cryptoOffset
  | cryptoLength
  | cryptoCopy
  | cryptoRecord
  | cryptoMark
  | application
  | pingGate
  | pingMark

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .pending => 0
    | .ack => 1
    | .closeValue => 2
    | .appSpace => 3
    | .handshakeSpace => 4
    | .cryptoGate => 5
    | .cryptoOffset => 6
    | .cryptoLength => 7
    | .cryptoCopy => 8
    | .cryptoRecord => 9
    | .cryptoMark => 10
    | .application => 11
    | .pingGate => 12
    | .pingMark => 13, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .pending => .pending
  | .ack => .ack
  | .closeValue => .varint
  | .appSpace => .space
  | .handshakeSpace => .space
  | .cryptoGate => .admission
  | .cryptoOffset => .varint
  | .cryptoLength => .length
  | .cryptoCopy => .copy
  | .cryptoRecord => .record
  | .cryptoMark => .mark
  | .application => .application
  | .pingGate => .admission
  | .pingMark => .mark

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .pending => select 166 164 132
  | .ack => select 231 208 166
  | .closeValue => select 398 376 300
  | .appSpace => select 496 468 398
  | .handshakeSpace => select 561 516 432
  | .cryptoGate => select 661 608 502
  | .cryptoOffset => select 783 700 574
  | .cryptoLength => select 840 768 642
  | .cryptoCopy => select 926 844 696
  | .cryptoRecord => select 1011 940 782
  | .cryptoMark => select 1024 948 790
  | .application => select 1107 1016 846
  | .pingGate => select 1194 1108 918
  | .pingMark => select 1225 1132 938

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

end Quic.FramesOut.Registered
