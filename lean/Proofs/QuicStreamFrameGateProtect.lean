import Proofs.QuicStreamFrameGateSlices

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring : Load p} {n d : Nat}

def nextLength (p : Profile) : Nat :=
  if p.stack = 8 then 9 else if p = .linuxRV then 6 else 8

structure GateIsolation (p : Profile) (b : Buffers) (ring : Load p)
    (slot : Address) : Prop where
  connAligned : b.connection.toNat % 8 = 0
  connExtent : (Region.mk b.connection 2224).Valid
  stack : (Region.mk (b.stackBase p) 64).Valid
  slotAligned : slot.toNat % 8 = 0
  slotExtent : (Region.mk slot 8).Valid
  ringExtent : (Region.mk ring.actualEntry (size p .ring)).Valid
  callExtent : (Region.mk ring.actualCall (nextLength p)).Valid
  slotCall : (Region.mk slot 8).Disjoint ⟨ring.actualCall,nextLength p⟩
  slotRing : Apart slot 8 ring.actualEntry (size p .ring)
  slotConn : Apart slot 8 b.connection 2224
  frameRing : Apart (b.stackBase p) 64 ring.actualEntry (size p .ring)
  frameGate : Apart (b.stackBase p) 64 (b.child .admission) (size p .gate)
  outStack : Apart (localPtr p b 120) 8 (b.stackBase p) (64+p.stack)
  outGate : Apart (localPtr p b 120) 8 (b.child .admission) (size p .gate)

theorem Geometry.isolate (g : Geometry p b) (code : GateText p b ring)
    (call : ring.actualCall = b.child .admission + MayElicit.callOffset p)
    (fit : d + 8 ≤ 64) (al : d%8 = 0) :
    GateIsolation p b ring (b.stackBase p + BitVec.ofNat 64 d) := by
  have stack : inside (gateRegion p b ring .stack) (b.stackBase p) 64 :=
    includes (m := 64+p.stack) (Nat.le_add_right _ _)
  have frame := subvalid (g.gateValid code .stack) stack
  have slot := inside_offset frame fit (by decide)
  have ringText : inside (gateRegion p b ring .ring) ring.actualEntry (size p .ring) :=
    includes (Nat.le_refl _)
  have gateText : inside (gateRegion p b ring .gate) (b.child .admission) (size p .gate) :=
    includes (Nat.le_refl _)
  have output : inside (gateRegion p b ring .output) (localPtr p b 120) 8 :=
    includes (Nat.le_refl _)
  have data : inside (gateRegion p b ring .conn) b.connection 2224 :=
    includes (m := 2240) (by decide)
  have site : inside (gateRegion p b ring .gate) ring.actualCall (nextLength p) := by
    rw [call]
    have ok := g.gateValid code .gate
    have eq : MayElicit.callOffset p = BitVec.ofNat 64 (MayElicit.callOffset p).toNat := by
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [eq]
    exact inside_offset ok (d := (MayElicit.callOffset p).toNat) (w := nextLength p)
      (by change _ ≤ size p .gate; cases p <;> decide) (by cases p <;> decide)
  exact ⟨g.gateAligned (ring := ring) .conn (by decide) (by decide),
    subvalid (g.gateValid code .conn) data,frame,g.lowAligned fit al,
    subvalid frame slot,g.gateValid code .ring,subvalid (g.gateValid code .gate) site,
    (g.gateApart code rfl (by decide) (subinside stack slot) site).disjoint,
    g.gateApart code rfl (by decide) (subinside stack slot) ringText,
    g.gateApart code rfl (by decide) (subinside stack slot) data,
    g.gateApart code rfl (by decide) stack ringText,
    g.gateApart code rfl (by decide) stack gateText,
    g.gateApart code (c := .stack) rfl (by decide) output (includes (Nat.le_refl _)),
    g.gateApart code rfl (by decide) output gateText⟩

end Quic.StreamFrame.Registered
