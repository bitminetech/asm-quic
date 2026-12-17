import Proofs.QuicConnFreeRemove

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


variable {l : Layout} {s : Member} {ss : List Member}

theorem apart {α : Type} {as bs : List α} (ok : (as ++ bs).Nodup)
    {x : α} (mem : x ∈ bs) : x ∉ as := by
  intro earlier
  exact (List.nodup_append.mp ok).2.2 x earlier x mem rfl

theorem Removed.remaining (r : Removed l s ss h k)
    (d : Directory l h (s :: ss)) (ok : (s.blocks ++ ss.flatMap Member.blocks).Nodup) :
    Directory l k ss := by
  have hdr := r.survives.header
  have bounds : StreamFree.Bounds l.base k.start := by rw [r.start]; exact d.bounds
  refine ⟨bounds, ⟨hdr.connTable, hdr.connCount, hdr.streamTable, hdr.streamCount, hdr.live⟩,
    r.survives.unique, reindex (l := l) (i := s.index) (xs := ss.map Member.index)
      r.survives.links, ?_⟩
  intro other member
  have keep : ∀ off ∈ other.blocks, off ∉ s.blocks :=
    fun off hit => apart ok (List.mem_flatMap.mpr ⟨other, member, hit⟩)
  have both := d.queues other (List.mem_cons_of_mem _ member)
  have present : other.index ∈ ss.map Member.index := List.mem_map.mpr ⟨other, member, rfl⟩
  have diff : s.index ≠ other.index := by
    intro eq
    exact r.survives.removed (show s.index ∈ ss.map Member.index from eq.symm ▸ present)
  have valid := d.links.valid (List.mem_cons_of_mem _ present)
  have fit := d.bounds.slot_fit valid
  have root := d.bounds.root_fit
  have before : l.base.table ≤ l.base.slot other.index := by
    unfold StreamFree.Layout.slot StreamAt.slotOffset
    omega
  have slots : l.base.slot other.index + 352 ≤ l.base.slot s.index ∨
      l.base.slot s.index + 352 ≤ l.base.slot other.index := by
    unfold StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride
    omega
  refine ⟨r.toTransfer.send both.1 ?_ (fun _ hit => keep _ (List.mem_append_left _ hit)),
    r.toTransfer.receive both.2 ?_ (fun _ hit => keep _ (List.mem_append_right _ hit))⟩
  all_goals
    apply r.outside
    all_goals first | unfold StreamDrop.headField; omega | unfold StreamDropRx.headField; omega

inductive Walk (l : Layout) (n : Nat) :
    {m : Bytes} → Heap m n → List Member → {u : Bytes} → Heap u n → Prop where
  | nil {m : Bytes} {h : Heap m n} (d : Directory l h []) : Walk l n h [] h
  | cons {m u v : Bytes} {h : Heap m n} {k : Heap u n} {g : Heap v n}
      {s : Member} {ss : List Member}
      (input : StreamFree.Input (focus l s ss) h s.tx s.rx)
      (one : Removed l s ss h k)
      (tail : Walk l n k ss g) : Walk l n h (s :: ss) g

theorem Directory.walk (d : Directory l h ss) (ok : (ss.flatMap Member.blocks).Nodup) :
    ∃ u, ∃ k : Heap u n, Walk l n h ss k := by
  induction ss generalizing m with
  | nil => exact ⟨_, _, .nil d⟩
  | cons s ss ih =>
    have valid := d.ready ok
    obtain ⟨mid, rest, one⟩ := remove (l := l) (s := s) (ss := ss) valid
    obtain ⟨last, g, tail⟩ := ih (one.remaining d ok)
      (List.nodup_append.mp (show (s.blocks ++ ss.flatMap Member.blocks).Nodup from ok)).2.1
    exact ⟨last, g, .cons valid one tail⟩

theorem Walk.retired (run : Walk l n h ss k) :
    Retire l n m ss u ∧ Transfer h k (ss.flatMap Member.blocks) ∧ Directory l k [] := by
  induction run with
  | nil d => exact ⟨.nil _, .refl _, d⟩
  | cons _ head _ ih =>
    exact ⟨.cons head.result ih.1, head.toTransfer.trans ih.2.1, ih.2.2⟩

end Quic.ConnFree
