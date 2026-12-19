import Proofs.QuicCryptoOutAppendGeometry
import Proofs.QuicCryptoOutFields

namespace Quic.CryptoOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.TlsAppend (atOffset suffixKey prefixSize imageLength)

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p}

theorem Geometry.appendCode (g : Geometry p b) : (b.appendCode p).Valid :=
  g.executable (by simp [Buffers.images])

theorem Geometry.suffixInside (g : Geometry p b) :
    inside (b.appendCode p) (atOffset b.append (prefixSize p)) (imageLength p) :=
  inside_offset g.appendCode (Nat.le_refl _) (by cases p <;> decide)

theorem Geometry.suffixNat (g : Geometry p b) :
    (atOffset b.append (prefixSize p)).toNat = b.append.toNat + prefixSize p :=
  offset_nat g.appendCode (d := prefixSize p) (w := imageLength p)
    (Nat.le_refl _) (by cases p <;> decide)

theorem Geometry.subLoad (g : Geometry p b) (resolved : Resolved l c) (loc : Located l c b) :
    ∃ sub : Load p, sub.linkedEntry = TlsAppend.linkedEntry p ∧
      sub.linkedCall ∈ TlsAppend.linkedCalls p ∧
      sub.actualEntry = atOffset c.append.actualEntry (prefixSize p) ∧
      sub.actualCall = c.append.actualCall := by
  have id := appendLinked resolved
  have rel : TlsAppend.linkedEntry p = c.append.linkedEntry + BitVec.ofNat 64 (prefixSize p) := by
    rw [id.1];cases p <;> rfl
  have nat : (TlsAppend.linkedEntry p).toNat = c.append.linkedEntry.toNat + prefixSize p := by
    rw [id.1];cases p <;> rfl
  have real := g.suffixNat
  rw [loc.append] at real
  refine ⟨⟨TlsAppend.linkedEntry p,c.append.linkedCall,c.append.slide,
    atOffset c.append.actualEntry (prefixSize p),c.append.actualCall,?_,c.append.callIdentity,
    c.append.pageSlide,c.append.elfFixed,?_,c.append.callNoWrap,
    c.append.displacement + BitVec.ofNat 64 (prefixSize p),?_⟩,rfl,id.2,rfl,rfl⟩
  · rw [atOffset,c.append.entryIdentity,rel];ac_rfl
  · rw [real,nat]
    have := c.append.entryNoWrap
    omega
  · rw [← BitVec.add_assoc,c.append.linkedTarget,← rel]

theorem Geometry.bodyGeo {m : HeapAlloc.Bytes} {q : Request} (g : Geometry p b)
    {h : HeapAlloc.Heap m b.extent} (layout : Layout h q)
    (source : q.count ≤ b.msgSize) (used : Nat) :
    TlsAppend.Geometry p (suffixKey p (b.appendKey p q used)) := by
  have ag := g.appendGeo layout source used
  have desc : inside (b.stack p) (b.descriptor p) 8 :=
    Geometry.inStack (Quic.StreamFree.Registered.subinside g.descriptor.1
      (show inside (Region.mk (b.descriptor p) 16) (b.descriptor p) 8 from ⟨Nat.le_refl _,by dsimp;omega⟩))
  have stack := Geometry.inStack g.nested
  have apart : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  have tls := g.tlsInside layout
  have image : b.appendCode p ∈ b.images p := by simp [Buffers.images]
  refine ⟨ag.validState,?_,g.tlsAligned layout,g.descriptor.2,source,?_,?_⟩
  · intro r hr
    simp only [TlsAppend.readLoans,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact g.sourceValid
    · exact subvalid g.stack desc
    · exact subvalid g.stack stack
    · exact subvalid g.appendCode g.suffixInside
  · intro r hr v hit bad
    have arena := submem tls hit
    simp only [TlsAppend.readLoans,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact g.msg _ (by simp [Buffers.regions]) v bad arena
    · exact apart v arena (submem desc bad)
    · exact apart v arena (submem stack bad)
    · exact g.stateApart (by simp [image]) v arena (submem g.suffixInside bad)
  · intro hit
    exact ag.resume (submem g.suffixInside hit)

end Quic.CryptoOut.Registered
