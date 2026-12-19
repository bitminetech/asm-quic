import Proofs.QuicTPReadCIDLayout

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Equal (address)
open Quic.CidIs.Registered (Public Leases ownCode calleeCode output borrowed inputs)

variable {p : Profile} {b : Buffers} {j : Identity} {target resume : Address} {count size : Nat}

/-- The two executable regions are supplied by the linked image. Data
    ranges and output separation follow from the reader's frame. -/
structure CIDCode (p : Profile) (b : Buffers) (target resume : Address) : Prop where
  primary : (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Valid
  tail : (Region.mk target (Quic.Equal.Registered.activeBytes p)).Valid
  separate : (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Disjoint
    ⟨target,Quic.Equal.Registered.activeBytes p⟩
  primaryAway : (b.stack p).Disjoint ⟨b.child .cid,CidIs.Registered.textSize p⟩
  tailAway : (b.stack p).Disjoint ⟨target,Quic.Equal.Registered.activeBytes p⟩
  outside : ¬ (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Contains resume ∧
    ¬ (Region.mk target (Quic.Equal.Registered.activeBytes p)).Contains resume

theorem Geometry.cidLeases (g : Geometry p b) (j : Identity)
    (code : CIDCode p b target resume) (count size : Nat) :
    Leases p (cidKey p b j target resume count size) [] := by
  let k := cidKey p b j target resume count size
  have small : k.readCount ≤ 20 := by
    unfold Public.readCount
    split
    · next ok => exact ok.2
    · decide
  have data : inside (b.scratch p) (b.slot p) k.readCount := by
    have big := g.slotWritable
    simp only [inside] at big ⊢
    omega
  have stack : inside (b.stack p) (b.stackBase p) p.stack := by
    simp [inside,Buffers.stack]
  have record := g.cidRecord j
  have payload := g.cidPayload j small
  have part := g.cidApart small
  have inStack : inside (b.stack p) (cell p b (resultOffset p)) 8 :=
    g.frameRead (by cases p <;> decide) (by decide)
  change Leases p k []
  refine ⟨?_,subvalid g.scratch g.cidOutput,?_,by simp,by simp,code.separate,code.outside,
    ?_,?_,?_,?_⟩
  · intro r h
    simp only [borrowed,inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact code.primary
    · exact code.tail
    · exact subvalid g.scratch data
    · exact subvalid g.record payload
    · exact subvalid g.scratch g.cidCount
    · exact subvalid g.record record
    · exact subvalid g.stack stack
  · intro r h x out other
    have onStack := submem inStack out
    simp only [borrowed,inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact code.primaryAway x onStack other
    · exact code.tailAway x onStack other
    · exact part.1 x out other
    · exact part.2.2.2 x out (submem payload other)
    · exact part.2.1 x out other
    · exact part.2.2.2 x out (submem record other)
    · exact part.2.2.1 x out other
  · change (b.slot p).toNat % 8 = 0
    have := g.slot_aligned
    omega
  · exact g.cellAligned (d := countOffset p) (by cases p <;> decide) (by cases p <;> decide)
  · exact g.connectionAligned (d := j.offset) (by cases j <;> decide) j.aligned
  · exact g.cellAligned (d := resultOffset p) (by cases p <;> decide) (by cases p <;> decide)

end Quic.TPRead.Registered
