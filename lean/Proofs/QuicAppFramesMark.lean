import Expected.QuicAppFramesMark
import Proofs.QuicAppFramesRecordEffect
import Proofs.QuicAppFramesBranch
import Expected.QuicAppFramesRegions

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid submem written)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
    {m s t : Bytes}

def markCall : Control → Call
  | .done => .doneMark
  | .response => .responseMark
  | .retire => .retireMark
  | .data => .dataMark
  | .streams => .streamsMark

theorem markKind (k : Control) : (markCall k).kind = .mark := by cases k <;> rfl

theorem markIndex (p : Profile) (k : Control) : (markCall k).index p = markSite p k := by
  cases k <;> rfl

def markWidth (p : Profile) (k : Control) :=
  if p.stack = 8 then match k with | .response | .streams => 7 | _ => 8 else 4

def leafDistance (p : Profile) (k : Control) : Nat :=
  (markCall k).offset p + match p with
    | .linuxRV => 2016
    | .linuxArm | .macosArm | .windowsArm => 2256
    | _ => 2272

theorem markTarget (k : Control) (placed : Located l calls b) :
    (calls (markSite p k)).actualEntry = b.child .mark := by
  rw [← markIndex,← Call.target _ placed,markKind]

theorem markLinked (k : Control) (bound : Resolved l calls) :
    Elicit.Registered.LinkedCall p (calls (markSite p k)) (markWidth p k) := by
  refine ⟨leafDistance p k,by cases p <;> cases k <;> decide,?_⟩
  rw [(bound _).2.1,(bound _).1]
  cases p <;> cases k <;> decide +kernel

theorem markSpan (k : Control) (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    inside (b.code p) (calls (markSite p k)).actualCall (p.callLength + markWidth p k) := by
  rw [← markIndex,Call.atCall _ linked placed bound]
  exact inside_offset g.code
    (by change _ ≤ (fetchImage p).length;cases p <;> cases k <;> decide +kernel)
    (by cases p <;> cases k <;> decide)

theorem markNext (k : Control) (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    inside (b.code p) (continuation (calls (markSite p k))) (markWidth p k) := by
  rw [← markIndex,Call.afterCall _ linked placed bound]
  exact inside_offset g.code
    (by change _ ≤ (fetchImage p).length;cases p <;> cases k <;> decide +kernel)
    (by cases p <;> cases k <;> decide)

theorem MarkText.protected (z : MarkText p b) {v : Address}
    (code : (markCode p b).Contains v) : ¬ Writable p b v := by
  have h := z.protectedData _ code
  rintro (⟨r,mem,hit⟩|hit|hit|hit|hit)
  · exact h.1 r mem hit
  · exact h.2.1 hit
  · exact h.2.2.1 hit
  · exact h.2.2.2.1 hit
  · exact h.2.2.2.2 hit

theorem Geometry.packetFlagsRange (g : Geometry p b) : inside b.record (b.packet+40) 8 :=
  inside_offset g.record (d := 40) (by change 40+8 ≤ 160;decide) (by decide)

theorem Geometry.flagAlign (g : Geometry p b) : (b.packet+40).toNat % 8 = 0 := by
  have loc : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  rw [loc,Nat.add_mod,g.aligned b.packet (by simp)]

theorem Geometry.flagSpan (g : Geometry p b) (k : Control) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    (Region.mk (b.packet+40) 8).Disjoint
      ⟨(calls (markSite p k)).actualCall,p.callLength + markWidth p k⟩ := by
  intro v hv hit
  exact g.separateReads b.record (by simp [Buffers.exclusive]) _ (by simp) v
    (submem g.packetFlagsRange hv) (submem (markSpan k g linked placed bound) hit)

theorem Geometry.flagCode (g : Geometry p b) (z : MarkText p b) :
    (Region.mk (b.packet+40) 8).Disjoint (markCode p b) :=
  fun v hv => z.packet v (submem g.packetFlagsRange hv)

structure Marked (b : Buffers) (flags : UInt64) (s t : Bytes) : Prop where
  recordOnly : RecordOnly b s t
  flagsWord : ∀ i < 8, byteView t (address (b.packet+40) i) =
    AddRef.littleEndianByte (Elicit.mark flags.toBitVec) i
  other : ∀ v : Address, ¬ (Region.mk (b.packet+40) 8).Contains v → t v.toNat = s v.toNat

theorem markEffect {flags : UInt64} (g : Geometry p b)
    (store : t = Quic.StreamFree.Registered.written s (b.packet+40) (Elicit.mark flags.toBitVec))
    (encoded : ∀ i < 8, byteView t (address (b.packet+40) i) =
      AddRef.littleEndianByte (Elicit.mark flags.toBitVec) i) : Marked b flags s t := by
  have other : ∀ v : Address, ¬ (Region.mk (b.packet+40) 8).Contains v → t v.toNat = s v.toNat := by
    intro v away
    rw [store,Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply]
    split
    · next hit => exact (away hit).elim
    · rfl
  exact ⟨fun v away => other v (fun hit => away (submem g.packetFlagsRange hit)),encoded,other⟩

end Quic.AppFrames.Registered
