import Proofs.QuicConnTellWalking

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.StreamTell.Registered (put)
open Quic.StreamFree.Registered (written)
variable {n : Nat} {h : Heap m n} {v : Address}

def flagEdit (l : Layout) (i : Nat) := l.conn+72 ≤ i ∧ i < l.conn+80

theorem Pending.changed (src : Pending l h tx prior xs)
    (e : Edits h (flagEdit l) (fun _ => True) t) :
    Pending l e.heap tx prior xs := by
  have low : fixedBytes ≤ l.conn := (connBounds src.bounds).1
  have mid : l.conn+2520 ≤ l.table := (connBounds src.bounds).2
  have high : l.table + l.streams*352 ≤ h.start := src.bounds.extent
  have live : readLE t (l.conn+4) 4 = readLE m (l.conn+4) 4 :=
    e.transit.field _ _ (.inr ⟨by omega,by omega⟩) (by unfold flagEdit;intros;omega)
  have rt : l.base.root = l.conn + 2184 := by rfl
  have root := e.transit.field l.base.root 8 (.inr ⟨src.bounds.root_fit.1,by rw [rt];omega⟩)
    (by rw [rt]; unfold flagEdit;intros;omega)
  have same (j : Nat) (valid : j < l.streams) (i w : Nat)
      (lo : l.slot j ≤ i) (hi : i+w ≤ l.slot j+352) : readLE t i w = readLE m i w := by
    have fit : fixedBytes ≤ l.slot j ∧ l.slot j+352 ≤ h.start ∧ l.slot j%8 = 0 :=
      src.bounds.slot_fit valid
    apply e.transit.field _ _ (.inr ⟨by omega,by omega⟩)
    unfold flagEdit Layout.slot StreamAt.slotOffset at *
    intros
    omega
  have head (i : Nat) (fit : i+8 ≤ fixedBytes) := e.fixed (d := i) (w := 8) fit
  refine ⟨src.bounds,⟨(head 912 (by decide)).trans src.header.connTable,
    (head 920 (by decide)).trans src.header.connCount,(head 928 (by decide)).trans src.header.streamTable,
    (head 936 (by decide)).trans src.header.streamCount,live.trans src.header.live⟩,
    src.unique,src.links.rebase (root.trans src.links.front_eq) ?_,src.separate,?_⟩
  · intro j hit
    have read := same j (src.links.valid hit)
    have addr : l.base.slot j = l.slot j := rfl
    rw [StreamFree.Layout.next,addr]
    exact ⟨read _ _ (by omega) (by omega),read _ _ (by omega) (by omega),read _ _ (by omega) (by omega)⟩
  · intro y mem
    apply (src.owned y mem).transfer e.transit _ (fun _ _ => trivial)
    exact fun _ _ _ _ => same _ (src.validSlot mem) _ _ (by omega) (by omega)

theorem Geometry.flagsNat (g : Geometry p b) :
    (b.connection+72).toNat = b.arena.toNat+(b.layout.conn+72) := by
  have a : (b.connection+72).toNat = b.connection.toNat+72 :=
    offset_nat (subvalid g.state g.connInside) (d := 72) (w := 8) (by dsimp;decide) (by decide)
  rw [a,g.connection_nat,Nat.add_assoc]

theorem flagsView (g : Geometry p b) (same : Matches b.extent (localBytes b t) (localBytes b m)) (v : Address) :
    Matches b.extent (localBytes b (written t (b.connection+72) v))
      (put (localBytes b m) (b.layout.conn+72) v) := by
  intro i hi
  simp only [localBytes,written,put,Write.apply,g.flagsNat,Nat.add_le_add_iff_left,Nat.add_assoc,
    Nat.add_lt_add_iff_left,Nat.add_sub_add_left]
  split
  · rfl
  · exact same i hi

theorem Pending.flags (src : Pending l h tx prior xs)
    (eq : Matches n t (put m (l.conn+72) v)) :
    Edits h (flagEdit l) (fun _ => True) t := by
  have low : fixedBytes ≤ l.conn := (connBounds src.bounds).1
  have mid : l.conn+2520 ≤ l.table := (connBounds src.bounds).2
  have high : l.table + l.streams*352 ≤ h.start := src.bounds.extent
  exact ((Edits.refl h _ _).word (d := l.conn+72) v (by omega) (by omega)
    (by unfold flagEdit;intros;omega)).view eq

theorem Pending.frozen (src : Pending l h tx prior xs)
    (e : Edits h (flagEdit l) (fun _ => True) t) : Frozen l m t := by
  have low : fixedBytes ≤ l.conn := (connBounds src.bounds).1
  have mid : l.conn+2520 ≤ l.table := (connBounds src.bounds).2
  have high : l.table + l.streams*352 ≤ h.start := src.bounds.extent
  exact ⟨fun _ _ _ => e.fixed (by unfold fixedBytes;omega),
    fun _ _ _ => e.transit.field _ _ (.inr ⟨by omega,by omega⟩) (by unfold flagEdit;intros;omega)⟩

end Quic.ConnTell.Registered
