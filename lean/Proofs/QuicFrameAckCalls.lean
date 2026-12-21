import Proofs.QuicFrameAckInstalled

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem Geometry.cellCode (g : Geometry p b) {d : Nat} (fit : d+8 ≤ frame p) :
    (Region.mk (cell p b d) 8).Disjoint (b.code p) := by
  intro v hv hc
  exact (g.codeProtected hc) (b.scratch p) (by simp) (submem (g.frameWord fit (by decide)) hv)

def callOffset {p : Profile} (i : Site p) :=
  (callSite i).edge.site.toNat - (linkMap p).entry.toNat

theorem callGeometry (p : Profile) : ∀ i : Site p,
    (callSite i).edge.site = (linkMap p).entry + BitVec.ofNat 64 (callOffset i) ∧
      callOffset i + (p.callLength+4) ≤ (fetchImage p).length := by
  cases p <;> decide +kernel

theorem Located.call (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (i : Site p) :
    (calls i).actualCall = b.entry + BitVec.ofNat 64 (callOffset i) := by
  rw [(calls i).callIdentity,(resolved i).2.1,(resolved i).2.2,(callGeometry p i).1,
    loc.entry,l.entryIdentity,base,BitVec.add_assoc,BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 (callOffset i))]

theorem Located.window (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (i : Site p) :
    inside (b.code p) (calls i).actualCall (p.callLength+4) := by
  rw [loc.call resolved base]
  exact inside_offset g.code (callGeometry p i).2 (by omega)

theorem Located.protected (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (i : Site p)
    {d : Nat} (fit : d+8 ≤ frame p) :
    (Region.mk (cell p b d) 8).Disjoint ⟨(calls i).actualCall,p.callLength+4⟩ :=
  fun v a h => g.cellCode fit v a (submem (loc.window resolved base g i) h)

theorem Located.resume (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (i : Site p) :
    inside (b.code p) (continuation (calls i)) 4 := by
  have slot := loc.window resolved base g i
  exact subinside slot (inside_offset (subvalid g.code slot) (d := p.callLength) (Nat.le_refl _) (by decide))

end Quic.FrameAck.Registered
