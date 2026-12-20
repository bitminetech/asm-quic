import Expected.QuicStreamFrameMark
import Proofs.QuicStreamFrameAddArea
import Expected.QuicStreamFrameRegions

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid submem written)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
  {fit : representable b.q} {m s t : Bytes}

def markOffset : Profile → Nat
  | .linuxRV => 360
  | .linuxArm | .macosArm | .windowsArm => 456
  | _ => 462

def leafDistance : Profile → Nat
  | .linuxRV => 0x1228
  | .linuxArm | .macosArm | .windowsArm => 0x1418
  | _ => 0x14fe

def markWidth (p : Profile) := if p.stack = 8 then 5 else 4

theorem markTarget (placed : Located l calls b) :
    (calls (markSite p)).actualEntry = b.child .mark :=
  (Call.elicit.target placed).symm

theorem markPosition (bound : Bound l calls b) :
    (calls (markSite p)).actualCall = b.entry + BitVec.ofNat 64 (markOffset p) := by
  have distance : (callSite (markSite p)).edge.site =
      (linkMap p).entry + BitVec.ofNat 64 (markOffset p) := by cases p <;> decide +kernel
  rw [(calls _).callIdentity,(bound.links _).2.1,(bound.links _).2.2,bound.base,l.entryIdentity,
    bound.entry,distance,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

theorem markLinked (bound : Bound l calls b) :
    Elicit.Registered.LinkedCall p (calls (markSite p)) (markWidth p) := by
  refine ⟨leafDistance p,by cases p <;> decide,?_⟩
  rw [(bound.links _).2.1,(bound.links _).1]
  cases p <;> decide +kernel

theorem markSpan (g : Geometry p b) (bound : Bound l calls b) :
    inside (b.code p) (calls (markSite p)).actualCall (p.callLength + markWidth p) := by
  rw [markPosition bound]
  exact inside_offset g.code (by change markOffset p + _ ≤ (fetchImage p).length
                                 cases p <;> decide +kernel) (by cases p <;> decide)

theorem markNext (g : Geometry p b) (bound : Bound l calls b) :
    inside (b.code p) (continuation (calls (markSite p))) (markWidth p) := by
  rw [continuation,markPosition bound,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside_offset g.code (by change markOffset p + p.callLength + _ ≤ (fetchImage p).length
                                 cases p <;> decide +kernel) (by cases p <;> decide)

theorem MarkText.protected (z : MarkText p b) {v : Address}
    (code : (markCode p b).Contains v) : ¬ Writable p b v := by
  rintro (hit|hit|hit|hit)
  · exact z.packet v hit code
  · exact z.wire v hit code
  · exact z.counts v hit code
  · exact z.stack v (submem (Geometry.scratchStack _ _) hit) code

theorem Geometry.flagAlign (g : Geometry p b) : (b.packet+40).toNat % 8 = 0 := by
  have loc : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  rw [loc,Nat.add_mod,g.aligned b.packet (by simp)]

theorem Geometry.flagSpan (g : Geometry p b) (bound : Bound l calls b) :
    (Region.mk (b.packet+40) 8).Disjoint
      ⟨(calls (markSite p)).actualCall,p.callLength + markWidth p⟩ := by
  intro v hv hit
  exact (g.codeProtected (submem (markSpan g bound) hit)).1 (submem g.flagRange hv)

theorem Geometry.flagCode (g : Geometry p b) (z : MarkText p b) :
    (Region.mk (b.packet+40) 8).Disjoint (markCode p b) :=
  fun v hv => z.packet v (submem g.flagRange hv)

theorem markEffect (g : Geometry p b)
    (store : t = written s (b.packet+40) (Elicit.mark b.q.gate.packetFlags.toBitVec))
    (flags : ∀ i < 8, byteView t (address (b.packet+40) i) =
      AddRef.littleEndianByte (Elicit.mark b.q.gate.packetFlags.toBitVec) i) : Marked b s t := by
  have other : ∀ v : Address, ¬ (Region.mk (b.packet+40) 8).Contains v → t v.toNat = s v.toNat := by
    intro v away
    rw [store,written,Quic.HeapAlloc.Write.apply]
    split
    · next hit => exact (away hit).elim
    · rfl
  exact ⟨fun v away => other v (fun hit => away (submem g.flagRange hit)),flags,other⟩

end Quic.StreamFrame.Registered
