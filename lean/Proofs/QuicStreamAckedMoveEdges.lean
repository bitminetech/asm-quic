import Proofs.QuicStreamAckedMoveMaps

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def partOf (pr : Profile) (op : Address × List UInt8) : Bool :=
  let off := (op.1 - (linkMap pr).entry).toNat
  decide (0 < op.2.length ∧ off + op.2.length ≤ (image pr).length ∧
    ∀ i : Fin op.2.length, (image pr)[off+i.val]? = op.2[i.val]?)

def movePair (pr : Profile) (b : Bool) :=
  (StreamAdvance.Registered.linkMap pr).incoming[if b then 0 else 1]?.getD
    ([],⟨0,[],[]⟩)

theorem moveFacts (pr : Profile) (b : Bool) :
    let pair := movePair pr b
    let site := moveSite b
    (linkMap pr).entry + BitVec.ofNat 64 (site.target pr) =
      (StreamAdvance.Registered.linkMap pr).entry ∧
    (site.edge pr).site = pair.2.site ∧ pair ∈ (StreamAdvance.Registered.linkMap pr).incoming ∧
    (pair.1 ++ [(pair.2.site,pair.2.call ++ pair.2.next)]).all (partOf pr) = true := by
  cases pr <;> cases b <;> refine ⟨rfl,rfl,?_,?_⟩
  all_goals
    first
    | exact List.mem_cons_self
    | exact List.mem_cons_of_mem _ List.mem_cons_self
    | decide +kernel

theorem Engines.heapEntry (eng : Engines d p) (h : Bound d p) (b : Bool) :
    eng.heap.actualEntry = (moveLayout p pr b).heapEntry := by
  change _ = p.entry + ((StreamAdvance.Registered.linkMap pr).heapEntry - (linkMap pr).entry)
  rw [eng.heap.entryIdentity,eng.releaseLink.1,eng.releaseLink.2.2,d.shared,
    h.base,l.entryIdentity,h.entry]
  bv_omega

theorem Engines.release (eng : Engines d p) (b : Bool) :
    StreamAdvance.Registered.releaseLoad (d.load (moveSite b)) eng.heap :=
  ⟨eng.releaseLink.1,eng.releaseLink.2.1,by rw [eng.releaseLink.2.2,d.shared,d.shared]⟩

theorem Engines.removal (eng : Engines d p) (b : Bool) :
    StreamAdvance.Registered.removeLoad (d.load (moveSite b)) eng.remove :=
  ⟨eng.removeLink.1,eng.removeLink.2.1,by rw [eng.removeLink.2.2,d.shared,d.shared]⟩

theorem Engines.removeEntry (eng : Engines d p) (h : Bound d p) (b : Bool) :
    eng.remove.actualEntry = (moveLayout p pr b).rangesPC pr := by
  unfold StreamAdvance.Registered.Buffers.rangesPC
  change _ = p.entry + BitVec.ofNat 64 ((moveSite b).target pr) + _
  rw [eng.remove.entryIdentity,eng.removeLink.1,eng.removeLink.2.2,d.shared,
    h.base,l.entryIdentity,h.entry,← (moveFacts pr b).1]
  bv_omega

end Quic.StreamAcked.Registered
