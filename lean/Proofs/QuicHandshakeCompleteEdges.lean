import Expected.QuicHandshakeCompleteSites
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {pr : Profile} {parent : Load pr} {p : Buffers}

theorem edgeFacts (pr : Profile) (k : Site) :
    (k.edge pr).site = (linkMap pr).entry + BitVec.ofNat 64 (k.offset pr) ∧
    (linkMap pr).children[k.index]? = some (k.edge pr,
      (linkMap pr).entry + BitVec.ofNat 64 (k.target pr)) ∧
    k.resume pr < (fetchImage pr).length ∧
    0 < (k.window pr).length ∧ k.offset pr + (k.window pr).length ≤ (fetchImage pr).length ∧
    ∀ i : Fin (k.window pr).length, (fetchImage pr)[k.offset pr+i.val]? = (k.window pr)[i.val]? := by
  cases pr <;> cases k <;> refine ⟨rfl,rfl,?_⟩ <;> decide +kernel

structure Bound {parent : Load pr} (d : Children parent) (p : Buffers) : Prop where
  entry : parent.linkedEntry = (linkMap pr).entry
  base : p.entry = parent.actualEntry
  valid : (p.code pr).Valid

namespace Bound
variable {d : Children parent} (h : Bound d p)
include h

theorem call (k : Site) : (d.load k).actualCall = p.entry + BitVec.ofNat 64 (k.offset pr) := by
  rw [(d.load k).callIdentity,d.call,d.shared,(edgeFacts pr k).1,h.base,parent.entryIdentity,h.entry]
  bv_omega

theorem dest (k : Site) : (d.load k).actualEntry = p.entry + BitVec.ofNat 64 (k.target pr) := by
  rw [(d.load k).entryIdentity,d.destination,d.shared,h.base,parent.entryIdentity,h.entry]
  bv_omega

theorem ret (k : Site) : continuation (d.load k) = p.entry + BitVec.ofNat 64 (k.resume pr) := by
  rw [continuation,h.call,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

theorem call_nat (k : Site) : (d.load k).actualCall.toNat = p.entry.toNat + k.offset pr := by
  obtain ⟨_,_,_,pos,fit,_⟩ := edgeFacts pr k
  rw [h.call]
  exact offset_nat h.valid fit pos

theorem within (k : Site) : (p.code pr).Contains (continuation (d.load k)) := by
  have lt := (edgeFacts pr k).2.2.1
  rw [h.ret]
  exact Quic.HeapAlloc.Registered.offset_in h.valid
    (show Quic.HeapFree.Registered.inside (p.code pr) p.entry (fetchImage pr).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) lt

end Bound
end Quic.HandshakeComplete.Registered
