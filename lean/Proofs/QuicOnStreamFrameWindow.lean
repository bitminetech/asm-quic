import Proofs.QuicOnStreamFrameRoom

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

def segmentOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 192
  | .linuxRV => 164
  | _ => 199

theorem segmentSite (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.segment.actualCall = b.entry + BitVec.ofNat 64 (segmentOff p) := by
  have h : (linkMap p).segment.site = (linkMap p).entry + BitVec.ofNat 64 (segmentOff p) := by
    cases p <;> decide +kernel
  rw [c.segment.callIdentity,e.entry,l.entryIdentity,link,r.segment.2.1,r.segment.2.2,h]
  ac_rfl

theorem segmentResume (b : Buffers) (p : Profile) :
    b.segmentResume p = b.entry + BitVec.ofNat 64 (segmentOff p) + BitVec.ofNat 64 p.callLength := by
  rw [BitVec.add_assoc]
  cases p <;> rfl


def setupOff (p : Profile) := segmentOff p - (linkMap p).segment.setup.length

theorem segmentEdge (p : Profile) :
    (linkMap p).segment ∈ (SegmentAdd.Registered.linkMap p).incoming := by
  cases p <;> exact List.mem_cons_self

theorem segmentBytes (p : Profile) :
    let txt := window (linkMap p).segment
    setupOff p + txt.length ≤ (fetchImage p).length ∧ 0 < txt.length ∧
    txt = ((fetchImage p).drop (setupOff p)).take txt.length := by
  cases p <;> decide +kernel

theorem segmentLocated (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    SegmentAdd.Registered.Located c.segment ⟨c.alloc⟩ (b.segment p) := by
  refine ⟨e.segment,e.heap,?_⟩
  change b.segmentResume p = c.segment.actualCall + BitVec.ofNat 64 p.callLength
  rw [segmentSite e r link, segmentResume]

theorem segmentBinding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (grant : ∀ v n, inside (b.code p) v n → exec v n) :
    SegmentAdd.Registered.callerBinding c.segment (b.segment p) read exec := by
  have loc := segmentSite e r link
  let text := window (linkMap p).segment
  let lo := b.entry + BitVec.ofNat 64 (setupOff p)
  have base : c.segment.actualCall - BitVec.ofNat 64 (linkMap p).segment.setup.length = lo := by
    rw [loc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    cases p <;> rfl
  have fits : inside (b.code p) lo text.length :=
    inside_offset (d := setupOff p) g.code (segmentBytes p).1 (segmentBytes p).2.1
  have pc : c.segment.actualCall.toNat = b.entry.toNat + segmentOff p := by
    rw [loc]
    exact offset_nat g.code (w := 1) (by change _ ≤ (fetchImage p).length; cases p <;> decide +kernel) (by decide)
  have enough : (linkMap p).segment.setup.length ≤ segmentOff p := by cases p <;> decide +kernel
  have mem : b.code p ∈ b.images p := List.mem_cons_self
  refine ⟨r.segment.1,(linkMap p).segment,segmentEdge p,?_⟩
  dsimp only
  rw [base]
  refine ⟨r.segment.2.1,by rw [pc]; omega,subvalid g.code fits,?_,?_,?_,grant _ _ fits,?_⟩
  · intro x hx hy
    exact g.answerApart (by simp [mem] : b.code p ∈ _) x (submem g.answerWords.1 hx) (submem fits hy)
  · intro x hx hy
    exact g.stateApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.stackApart mem x (submem g.segmentRead hx) (submem fits hy)
  · exact imageWindow (d := setupOff p) (window := text) image (segmentBytes p).2.2

end Quic.OnStreamFrame.Registered
