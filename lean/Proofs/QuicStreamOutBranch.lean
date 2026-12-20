import Expected.QuicStreamOutContract

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

/-- Each call has its own site, including repeated visits to a shared helper. -/
inductive Call where
  | lookup
  | resetGate
  | resetID
  | resetCode
  | resetFinal
  | resetRecord
  | resetMark
  | stopGate
  | stopID
  | stopCode
  | stopRecord
  | stopMark
  | creditGate
  | creditID
  | creditValue
  | creditRecord
  | creditMark
  | remove
  | data

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .lookup => 0
    | .resetGate => 1
    | .resetID => 2
    | .resetCode => 3
    | .resetFinal => 4
    | .resetRecord => 5
    | .resetMark => 6
    | .stopGate => 7
    | .stopID => 8
    | .stopCode => 9
    | .stopRecord => 10
    | .stopMark => 11
    | .creditGate => 12
    | .creditID => 13
    | .creditValue => 14
    | .creditRecord => 15
    | .creditMark => 16
    | .remove => 17
    | .data => 18, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .lookup => .index
  | .resetGate => .admission
  | .resetID => .varint
  | .resetCode => .varint
  | .resetFinal => .varint
  | .resetRecord => .record
  | .resetMark => .mark
  | .stopGate => .admission
  | .stopID => .varint
  | .stopCode => .varint
  | .stopRecord => .record
  | .stopMark => .mark
  | .creditGate => .admission
  | .creditID => .varint
  | .creditValue => .varint
  | .creditRecord => .record
  | .creditMark => .mark
  | .remove => .remove
  | .data => .frame

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .lookup => select 94 96 78
  | .resetGate => select 179 164 126
  | .resetID => select 227 204 154
  | .resetCode => select 277 252 190
  | .resetFinal => select 327 300 226
  | .resetRecord => select 390 364 278
  | .resetMark => select 399 372 286
  | .stopGate => select 465 428 328
  | .stopID => select 513 468 356
  | .stopCode => select 563 516 392
  | .stopRecord => select 626 580 444
  | .stopMark => select 635 588 452
  | .creditGate => select 715 652 506
  | .creditID => select 763 692 534
  | .creditValue => select 816 740 570
  | .creditRecord => select 871 792 610
  | .creditMark => select 880 800 618
  | .remove => select 1004 904 720
  | .data => select 1258 1132 924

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

end Quic.StreamOut.Registered
