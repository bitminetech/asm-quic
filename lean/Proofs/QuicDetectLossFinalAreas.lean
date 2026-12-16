import Proofs.QuicDetectLossLookupAreas
import Proofs.QuicDetectLossTiming

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

open Quic.Baseline (Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Buffers} {mem : Bytes} {pr : Profile} {v : Address}

def sentOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 24

def spanOff (pr : Profile) := localStart pr + 48

def stackArg (p : Buffers) (pr : Profile) (j : Nat) := p.frameBase pr + BitVec.ofNat 64 j

theorem Geometry.stackArgArea (g : Geometry pr p) (al : p.sp.toNat % 16 = pr.stack)
    (j : Nat) (choice : j = sentOff pr ∨ j = spanOff pr) :
    inside (p.stackRead pr) (stackArg p pr j) 8 ∧ CCLost.AlignedExtent (stackArg p pr j) 8 := by
  have fit : j+8 ≤ ownSize pr ∧ j%8 = 0 := by
    rcases choice with rfl | rfl <;> cases pr <;> decide
  have area := g.in_frame fit.1 (by decide : 0 < 8)
  refine ⟨g.stack_read area,?_,Nat.le_trans area.2 g.write_valid⟩
  have pos : (stackArg p pr j).toNat = (p.frameBase pr).toNat+j :=
    offset_nat g.frame_valid fit.1 (by decide : 0 < 8)
  rw [pos]
  have clock := g.frame_align al
  omega

theorem Input.fullExtent (a : Input mem p) (g : Geometry pr p) :
    CCLost.AlignedExtent (ptrConn mem p) CCLost.connectionSize :=
  ⟨a.conn_align g,Nat.le_trans (a.connArea g).2 g.stateValid⟩

theorem Input.apartCode (a : Input mem p) (g : Geometry pr p) {len : Nat}
    (code : Installed pr p ⟨v,len⟩) :
    CCLost.Apart (ptrConn mem p) CCLost.connectionSize v len := by
  intro i hi j hj eq
  have hit := offset_in g.stateValid (a.connArea g) hi
  rw [eq] at hit
  exact code.arena _ hit (offset_in code.valid
    (show inside ⟨v,len⟩ v len from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)

theorem Input.apartSlot (a : Input mem p) (g : Geometry pr p)
    (insideStack : inside (p.stackRead pr) v 8) :
    CCLost.Apart (ptrConn mem p) CCLost.connectionSize v 8 := by
  intro i hi j hj eq
  have hit := offset_in g.stateValid (a.connArea g) hi
  rw [eq] at hit
  exact g.stateApart _ hit (offset_in g.stackValid insideStack hj)

theorem Input.apartNow (a : Input mem p) (g : Geometry pr p) :
    CCLost.Apart (ptrConn mem p) CCLost.connectionSize (p.state+208) 8 := by
  intro i hi j hj eq
  have t : (ptrConn mem p).toNat = p.state.toNat + a.c := by
    unfold ptrConn
    rw [← BitVec.setWidth_eq (connWord mem p),← BitVec.ofNat_toNat,a.conn_nat]
    exact offset_nat g.stateValid a.full.2 (by decide : 0 < 2520)
  have pos : (p.state+208+BitVec.ofNat 64 j).toNat = p.state.toNat+(208+j) := by
    change (p.state+BitVec.ofNat 64 208+BitVec.ofNat 64 j).toNat = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_nat g.stateValid (show 208+j+1 ≤ p.extent by have := a.header.2;omega) (by decide : 0 < 1)
  have ge : (ptrConn mem p).toNat ≤ (ptrConn mem p + BitVec.ofNat 64 i).toNat := by
    have inConn := offset_in (a.fullExtent g).2
      (show inside ⟨ptrConn mem p,CCLost.connectionSize⟩ (ptrConn mem p) CCLost.connectionSize from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    exact inConn.1
  rw [eq,pos,t] at ge
  have := a.afterHeader
  omega

end Quic.DetectLoss.Registered
