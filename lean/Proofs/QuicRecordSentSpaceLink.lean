import Proofs.QuicRecordSentRecordLink
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


open Quic.Put24.Contract (Load)
open Quic.Space.Registered (LinkedCall incoming Site)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Load p} {c : Calls p}

def spaceOff : Profile → Nat
  | .linuxRV => 196
  | .linuxX86 | .windowsX86 | .macosX86 => 206
  | _ => 188

def spaceSite (p : Profile) : Site := (incoming p)[1]'(by cases p <;> decide +kernel)
def spaceBytes (p : Profile) := (spaceSite p).call ++ (spaceSite p).continuation

theorem spaceCall (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry) :
    c.space.actualCall = b.entry + BitVec.ofNat 64 (spaceOff p) := by
  have h : (linkMap p).space.site = (linkMap p).entry + BitVec.ofNat 64 (spaceOff p) := by
    cases p <;> decide +kernel
  rw [c.space.callIdentity,e.entry,l.entryIdentity,link,r.space.2.1,r.space.2.2,h]
  ac_rfl

theorem spaceInside (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) : inside (b.code p) c.space.actualCall (spaceBytes p).length := by
  rw [spaceCall e r link]
  exact inside_offset g.code (d := spaceOff p)
    (by change spaceOff p + (spaceBytes p).length ≤ (fetchImage p).length; cases p <;> decide +kernel)
    (by cases p <;> decide +kernel)

theorem spaceLinked (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) {read} (image : readsImage read b.entry (fetchImage p))
    {exec : Address → Nat → Prop} (executable : exec c.space.actualCall (spaceBytes p).length) :
    LinkedCall p c.space read exec (b.locator p) := by
  have hit := spaceInside e r link g
  have d := g.resultText (show b.code p ∈ b.images p by simp [Buffers.images])
  refine ⟨?_,spaceSite p,List.getElem_mem _,?_,subvalid g.code hit,executable,
    fun _ o i => d _ o (submem hit i),?_⟩
  · rw [r.space.1]; cases p <;> decide +kernel
  · rw [r.space.2.1]; cases p <;> decide +kernel
  · rw [spaceCall e r link]
    apply imageWindow image
    cases p <;> decide +kernel

theorem Geometry.spaceWindow (g : Geometry p b) {w} (small : w ≤ 64) :
    (Region.mk b.space w).Valid ∧ (Region.mk (b.locator p) 8).Disjoint ⟨b.space,w⟩ := by
  have bin : b.spaceCode ∈ b.images p := by simp [Buffers.images]
  have hit : inside b.spaceCode b.space w := ⟨Nat.le_refl _,Nat.add_le_add_left small _⟩
  exact ⟨subvalid (g.executable bin) hit,fun _ o i => g.resultText bin _ o (submem hit i)⟩

theorem Geometry.locatorRequest (g : Geometry p b) :
    (Region.mk (b.locator p) 8).Disjoint ⟨b.request + 16,8⟩ :=
  fun _ o i => g.eventApart (by simp : b.stack p ∈ _) _
    (submem (g.requestWord (d := 16) (by decide) (by decide)).hit i) (submem g.resultSlot o)

theorem validSpace (h : Valid x) : Space.Registered.validIndex (BitVec.ofNat 64 x.space) := by
  have := h.space
  unfold Space.Registered.validIndex
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact h.space

end Quic.RecordSent.Registered
