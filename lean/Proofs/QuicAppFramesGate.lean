import Expected.QuicAppFramesGate
import Proofs.QuicAppFramesReport
import Proofs.QuicAppFramesBranch

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Access)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subinside submem subvalid)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring l : Load p} {calls : Calls p}

def gateCall : Control → Call
  | .done => .doneGate
  | .response => .responseGate
  | .retire => .retireGate
  | .data => .dataGate
  | .streams => .streamsGate

theorem gateKind (c : Control) : (gateCall c).kind = .admission := by cases c <;> rfl

theorem gateBinding (c : Control) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    (target : ring.linkedEntry = (MayElicit.coordinates p).ring)
    (site : ring.linkedCall = (MayElicit.coordinates p).call)
    (slide : ring.slide = l.slide) :
    MayElicit.Contract.Binding p ring (gateKey p b ring c) ∧
    continuation (calls ((gateCall c).index p)) = (gateKey p b ring c).continuation := by
  let j := gateCall c
  let u := calls (j.index p)
  obtain ⟨entry,_,same⟩ := bound (j.index p)
  have child : b.child .admission = u.actualEntry := by
    rw [← gateKind c]
    exact j.target placed
  have dest : u.linkedEntry = (MayElicit.coordinates p).gate :=
    entry.trans (by cases p <;> cases c <;> rfl)
  refine ⟨⟨?_,?_,rfl,target,site⟩,?_⟩
  · change b.child .admission = _
    rw [child,u.entryIdentity,dest,slide]
    exact congrArg _ same
  · change ((b.child .admission).toNat : Int) = _
    rw [child,u.entryNoWrap,dest,slide]
    rw [show u.slide = _ from same]
  · rw [(gateCall c).afterCall linked placed bound]
    cases p <;> cases c <;> rfl

namespace Geometry
variable (g : Geometry p b)
include g

theorem gateEnd : (gateBase p b).toNat + (64 + p.stack) = (b.fp p).toNat := by
  have bound := g.below
  have fp := g.fp_nat
  have depthFit : 64 + p.stack ≤ depth p := by cases p <;> decide
  unfold writable at bound
  unfold gateBase childSP
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,g.nested_sp]; simp;omega),g.nested_sp]
  simp
  omega

theorem gateScratch : inside (b.scratch p) (gateBase p b) (64 + p.stack) := by
  have := g.gateEnd
  have bound := g.below
  have fp := g.fp_nat
  have depthFit : 64 + p.stack ≤ depth p := by cases p <;> decide
  simp only [inside,Buffers.scratch,g.child_nat,writable] at *
  omega

theorem gateStack : inside (b.stack p) (gateBase p b) (64 + p.stack) :=
  subinside (scratchStack p b) g.gateScratch

theorem localFit {off : Nat} (fit : off + 8 ≤ 80) :
    (localPtr p b off).toNat = (b.fp p).toNat + (bodyStart p + off) :=
  offset_nat g.frameValid (w := 8) (by cases p <;> simp [bodyStart,frame] <;> omega) (by decide)

theorem localInside {off n : Nat} (fit : off + n ≤ 80) (pos : 0 < n) :
    inside (b.stack p) (localPtr p b off) n :=
  subinside (scratchStack p b)
    (g.frameWord (off := bodyStart p + off) (by cases p <;> simp [bodyStart,frame] <;> omega) pos)

theorem localAlign {off : Nat} (fit : off + 8 ≤ 80) (al : off % 8 = 0) :
    (localPtr p b off).toNat % 8 = 0 := by
  rw [g.localFit fit]
  have := g.fp_aligned
  have : bodyStart p % 8 = 0 := by cases p <;> decide
  omega

theorem spaceLocation :
    (gateSpace p b = b.request + 8 ∧ inside b.args (gateSpace p b) 8) ∨
    ((gateSpace p b).toNat = (b.fp p).toNat + 112 ∧ inside (b.stack p) (gateSpace p b) 8) := by
  unfold gateSpace
  split
  next h =>
    have fit : 112 + 8 ≤ frame p := by cases p <;> decide
    exact .inr ⟨offset_nat g.frameValid fit (by decide),
      subinside (scratchStack p b) (g.frameWord fit (by decide))⟩
  next => exact .inl ⟨rfl,inside_offset g.args (d := 8) (by change 8+8 ≤ 32; decide) (by decide)⟩

theorem spaceRead : reads p b (gateSpace p b) 8 := by
  rcases g.spaceLocation with h|h
  · exact .inr (.inl h.2)
  · exact .inr (.inr (.inr h.2))

theorem packetRange : inside b.record (b.packet + 40) 16 :=
  inside_offset g.record (d := 40) (by change 40 + 16 ≤ 160; decide) (by decide)

theorem gateConnection : inside b.state b.connection 2240 :=
  subinside g.connRange (includes (m := 2520) (by decide))

theorem gateValid (code : GateText p b ring) (a : Area) : (gateRegion p b ring a).Valid := by
  cases a
  · exact code.valid .gate (by simp)
  · exact code.valid .ring (by simp)
  · exact subvalid g.stack g.gateStack
  · exact subvalid g.state g.gateConnection
  · exact subvalid g.record g.packetRange
  · rcases g.spaceLocation with h|h
    · exact subvalid g.args h.2
    · exact subvalid g.stack h.2
  · exact subvalid g.stack (g.localInside (off := 48) (n := 8) (by decide) (by decide))
  · exact subvalid g.stack (g.localInside (off := 56) (n := 8) (by decide) (by decide))

theorem gateAligned (a : Area) (noGate : a ≠ .gate) (noRing : a ≠ .ring) :
    ((gateKey p b ring .done).base a).toNat % 8 = 0 := by
  cases a <;> try contradiction
  · change (gateBase p b).toNat % 8 = 0
    have h := g.gateEnd
    have := g.fp_aligned
    cases p <;> simp only [Profile.stack] at h <;> omega
  · change b.connection.toNat % 8 = 0
    rw [g.connection_nat]
    have := g.connAlign
    have := g.aligned b.arena (by simp)
    omega
  · have eq := offset_nat g.record (d := 40) (w := 16) (by change 40 + 16 ≤ 160; decide) (by decide)
    change (b.packet + 40).toNat = b.packet.toNat + 40 at eq
    change (b.packet + 40).toNat % 8 = 0
    have := g.aligned b.packet (by simp)
    omega
  · change (gateSpace p b).toNat % 8 = 0
    rcases g.spaceLocation with h|h
    · rw [h.1]
      have eq := offset_nat g.args (d := 8) (w := 8) (by change 8+8 ≤ 32; decide) (by decide)
      change (b.request + 8).toNat = b.request.toNat + 8 at eq
      have := g.aligned b.request (by simp)
      omega
    · have := g.fp_aligned
      omega
  · exact g.localAlign (off := 48) (by decide) (by decide)
  · exact g.localAlign (off := 56) (by decide) (by decide)

end Geometry

end Quic.AppFrames.Registered
