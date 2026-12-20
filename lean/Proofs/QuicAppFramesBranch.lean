import Expected.QuicAppFramesContract

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

/-- Each call has its own site, including repeated visits to a shared helper. -/
inductive Call where
  | doneGate
  | doneRecord
  | doneMark
  | responseGate
  | responseMark
  | retireGate
  | retireValue
  | retireRecord
  | retireMark
  | dataGate
  | dataValue
  | dataRecord
  | dataMark
  | streamsGate
  | streamsValue
  | streamsRecord
  | streamsMark
  | lookup
  | stream

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .doneGate => 0
    | .doneRecord => 1
    | .doneMark => 2
    | .responseGate => 3
    | .responseMark => 4
    | .retireGate => 5
    | .retireValue => 6
    | .retireRecord => 7
    | .retireMark => 8
    | .dataGate => 9
    | .dataValue => 10
    | .dataRecord => 11
    | .dataMark => 12
    | .streamsGate => 13
    | .streamsValue => 14
    | .streamsRecord => 15
    | .streamsMark => 16
    | .lookup => 17
    | .stream => 18, by cases p <;> cases j <;> decide⟩

def kind : Call → Callee
  | .doneGate => .admission
  | .doneRecord => .record
  | .doneMark => .mark
  | .responseGate => .admission
  | .responseMark => .mark
  | .retireGate => .admission
  | .retireValue => .varint
  | .retireRecord => .record
  | .retireMark => .mark
  | .dataGate => .admission
  | .dataValue => .varint
  | .dataRecord => .record
  | .dataMark => .mark
  | .streamsGate => .admission
  | .streamsValue => .varint
  | .streamsRecord => .record
  | .streamsMark => .mark
  | .lookup => .index
  | .stream => .stream

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .doneGate => select 114 128 100
  | .doneRecord => select 168 176 138
  | .doneMark => select 177 184 146
  | .responseGate => select 235 240 190
  | .responseMark => select 283 284 256
  | .retireGate => select 357 340 296
  | .retireValue => select 404 380 324
  | .retireRecord => select 471 432 364
  | .retireMark => select 480 440 372
  | .dataGate => select 546 496 414
  | .dataValue => select 593 536 446
  | .dataRecord => select 656 592 492
  | .dataMark => select 665 600 500
  | .streamsGate => select 731 656 542
  | .streamsValue => select 778 696 574
  | .streamsRecord => select 841 752 620
  | .streamsMark => select 850 760 628
  | .lookup => select 904 796 658
  | .stream => select 1008 876 722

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

end Quic.AppFrames.Registered
