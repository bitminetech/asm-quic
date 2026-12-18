import Reference.QuicOnMaxStreamData
import Proofs.QuicPeerStreamResolved

namespace Quic.OnMaxStreamData

open Quic.HeapAlloc
open Quic.PeerStream.Registered
open Quic.StreamDropRx (write_other)
open EthLib.Networking.Quic (Varint)

variable {b : Buffers} {x m : Bytes} {r : Resources b x} {v : Varint}
  {l : StreamFree.Layout} {k i : Nat} {xs : List Nat}

theorem frame_valid (id v : Varint) : (frame id v).Valid := by trivial

theorem unchanged (o : Outcome) (v : Varint) :
    (increase o v).error = o.error ∧ (increase o v).offset = o.offset := by
  unfold increase
  split <;> exact ⟨rfl,rfl⟩

theorem fieldOutside (i j : Nat) (l : StreamFree.Layout) (w : Nat) (d n : Nat)
    (h : d+n ≤ 120) :
    HeapFree.WriteApart ⟨l.slot i + 120,8,w⟩ (l.slot j + d) n := by
  unfold HeapFree.WriteApart StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride
  dsimp
  omega

theorem creditLinks (links : StreamFree.Links l m k xs) (w : Nat)
    (apart : HeapFree.WriteApart ⟨l.slot i + 120,8,w⟩ k 8) :
    StreamFree.Links l ((Write.mk (l.slot i + 120) 8 w).apply m) k xs := by
  induction links with
  | nil h => exact .nil ((write_other _ _ _ _ apart).trans h)
  | @cons p j rest ptr valid live owner tail ih =>
    apply StreamFree.Links.cons ((write_other _ _ _ _ apart).trans ptr) valid
    · exact (write_other _ _ _ _ (fieldOutside i j l w 4 4 (by decide))).trans live
    · exact (write_other _ _ _ _ (fieldOutside i j l w 8 8 (by decide))).trans owner
    · apply ih
      exact fieldOutside i j l w 24 8 (by decide)

theorem creditDirectory (r : Resources b x) (v : Varint) :
    ValidDirectory r (increase (expected r) v).arena := by
  unfold increase
  split
  · exact validReference r
  next nz =>
    obtain ⟨i,ok,hit,_⟩ := resolvedSlot r nz
    obtain ⟨added,h,nd,links,num,limit,size⟩ := validReference r
    dsimp only
    rw [hit]
    have fit := r.input.bounds.slot_fit ok
    have root := StreamNew.root_before r.input.bounds i
    unfold StreamFree.Layout.root at root
    unfold fixedBytes at fit
    have before (p n : Nat) (hp : p+n ≤ r.layout.base.slot i) :=
      write_other (expected r).arena ⟨r.layout.base.slot i + 120,8,credit (expected r) v⟩ p n
        (.inr (by dsimp; omega))
    refine ⟨added,?_,nd,creditLinks links _ (.inr ?_),?_,?_,size⟩
    · exact ⟨(before _ _ (by unfold ConnAt.metadataOffset; omega)).trans h.connTable,
        (before _ _ (by omega)).trans h.connCount,
        (before _ _ (by unfold StreamAt.metadataOffset; omega)).trans h.streamTable,
        (before _ _ (by omega)).trans h.streamCount,
        (before _ _ (by omega)).trans h.live⟩
    · dsimp [StreamFree.Layout.root]; omega
    · exact (before _ _ (by omega)).trans num
    · rw [before _ _ (by omega)]
      exact limit

end Quic.OnMaxStreamData
