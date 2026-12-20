import Expected.QuicStreamFrameGate
import Proofs.QuicStreamFrameReader

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Access)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subinside submem subvalid)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring l : Load p} {calls : Calls p}

theorem gateBinding (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    (target : ring.linkedEntry = (MayElicit.coordinates p).ring)
    (site : ring.linkedCall = (MayElicit.coordinates p).call)
    (slide : ring.slide = l.slide) :
    MayElicit.Contract.Binding p ring (gateKey p b ring) ∧
    continuation (calls (gateSite p)) = (gateKey p b ring).continuation := by
  let c := calls (gateSite p)
  obtain ⟨entry,call,same⟩ := bound (gateSite p)
  have child : b.child .admission = c.actualEntry := by
    have eq := placed.child (gateSite p)
    rw [show (callSite (gateSite p)).kind = .admission by cases p <;> rfl] at eq
    exact eq
  have dest : c.linkedEntry = (MayElicit.coordinates p).gate :=
    entry.trans (by cases p <;> rfl)
  have off : (callSite (gateSite p)).edge.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (gateNext p) := by cases p <;> decide +kernel
  refine ⟨⟨?_,?_,rfl,target,site⟩,?_⟩
  · change b.child .admission = _
    rw [child,c.entryIdentity,dest,slide]
    exact congrArg _ same
  · change ((b.child .admission).toNat : Int) = _
    rw [child,c.entryNoWrap,dest,slide]
    rw [show c.slide = _ from same]
  · change c.actualCall + _ = b.entry + BitVec.ofNat 64 (gateNext p)
    rw [c.callIdentity,show c.linkedCall = _ from call,show c.slide = _ from same,
      placed.entry,l.entryIdentity,linked,BitVec.add_assoc,BitVec.add_comm l.slide,
      ← BitVec.add_assoc,off,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

namespace Geometry
variable (g : Geometry p b)
theorem lowStack : childSP p b - 64 = b.stackBase p := by
  unfold childSP Buffers.fp Buffers.stackBase writable depth
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

theorem gateStack : inside (b.stack p) (b.stackBase p) (64 + p.stack) := by
  simp only [inside,Buffers.stack,writable,depth]
  omega

include g

theorem connRange : inside b.state b.connection 2240 := by
  exact inside_offset g.state g.conn (by decide)

theorem packetRange : inside b.record (b.packet + 40) 16 :=
  inside_offset g.record (d := 40) (by change 40 + 16 ≤ 160; decide) (by decide)

theorem spaceRange : inside b.args (b.request + 40) 8 :=
  inside_offset g.args (d := 40) (by change 40 + 8 ≤ 64; decide) (by decide)

theorem gateValid (code : GateText p b ring) (a : Area) : (gateRegion p b ring a).Valid := by
  cases a
  · exact code.valid .gate (by simp)
  · exact code.valid .ring (by simp)
  · exact subvalid g.stack gateStack
  · exact subvalid g.state g.connRange
  · exact subvalid g.record g.packetRange
  · exact subvalid g.args g.spaceRange
  · exact subvalid g.stack (g.localInside (off := 112) (n := 8) (by decide) (by decide))
  · exact subvalid g.stack (g.localInside (off := 120) (n := 8) (by decide) (by decide))

theorem gateAligned (a : Area) (noGate : a ≠ .gate) (noRing : a ≠ .ring) :
    ((gateKey p b ring).base a).toNat % 8 = 0 := by
  cases a <;> try contradiction
  · change (b.stackBase p).toNat % 8 = 0
    have h := g.child_aligned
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
  · have eq := offset_nat g.args (d := 40) (w := 8) (by change 40 + 8 ≤ 64; decide) (by decide)
    change (b.request + 40).toNat = b.request.toNat + 40 at eq
    change (b.request + 40).toNat % 8 = 0
    have := g.aligned b.request (by simp)
    omega
  · exact g.localAlign (off := 112) (by decide) (by decide)
  · exact g.localAlign (off := 120) (by decide) (by decide)

end Geometry

end Quic.StreamFrame.Registered
