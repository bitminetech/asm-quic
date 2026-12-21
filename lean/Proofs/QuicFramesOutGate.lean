import Expected.QuicFramesOutGate
import Proofs.QuicFramesOutReport
import Proofs.QuicFramesOutBranch
import Proofs.QuicFramesOutFields

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Access)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subinside submem subvalid)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring l : Load p} {calls : Calls p}

def gateCall : GateUse → Call
  | .crypto => .cryptoGate
  | .ping => .pingGate

theorem gateKind (c : GateUse) : (gateCall c).kind = .admission := by cases c <;> rfl

theorem gateBinding (c : GateUse) (linked : l.linkedEntry = (linkMap p).entry)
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

theorem gateLocalFit {off : Nat} (fit : off + 8 ≤ 80) :
    (localPtr p b off).toNat = (b.fp p).toNat + (bodyStart p + off) :=
  offset_nat g.frameValid (w := 8) (by cases p <;> simp [bodyStart,frame] <;> omega) (by decide)

theorem gateLocalInside {off n : Nat} (fit : off + n ≤ 80) (pos : 0 < n) :
    inside (b.stack p) (localPtr p b off) n :=
  subinside (scratchStack p b)
    (g.frameWord (off := bodyStart p + off) (by cases p <;> simp [bodyStart,frame] <;> omega) pos)

theorem gateLocalAlign {off : Nat} (fit : off + 8 ≤ 80) (al : off % 8 = 0) :
    (localPtr p b off).toNat % 8 = 0 := by
  rw [g.gateLocalFit fit]
  have := g.fp_aligned
  have : bodyStart p % 8 = 0 := by cases p <;> decide
  omega

theorem gateSpaceHit : inside b.state (gateSpace p b) 8 := Field.valid g .keys

theorem gateSpaceRead : reads p b (gateSpace p b) 8 := .inl g.gateSpaceHit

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
  · exact subvalid g.state g.gateSpaceHit
  · exact subvalid g.stack (g.gateLocalInside (off := 48) (n := 8) (by decide) (by decide))
  · exact subvalid g.stack (g.gateLocalInside (off := 56) (n := 8) (by decide) (by decide))

theorem gateAligned (a : Area) (noGate : a ≠ .gate) (noRing : a ≠ .ring) :
    ((gateKey p b ring .crypto).base a).toNat % 8 = 0 := by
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
  · exact Field.aligned g .keys
  · exact g.gateLocalAlign (off := 48) (by decide) (by decide)
  · exact g.gateLocalAlign (off := 56) (by decide) (by decide)

end Geometry

end Quic.FramesOut.Registered
