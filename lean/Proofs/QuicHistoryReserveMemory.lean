import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveReady

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Bytes readLE Write)
attribute [local irreducible] readLE Write.apply

variable {m₀ m m' data : Bytes} {n i j x : Nat}

def Covers (r : Region) (i : Nat) := r.base.toNat ≤ i ∧ i < r.base.toNat + r.size

theorem Within.covers (h : Within r q) (hi : Covers r i) : Covers q i :=
  ⟨Nat.le_trans h.1 hi.1,Nat.lt_of_lt_of_le hi.2 h.2⟩

theorem Covers.contains (h : Covers r i) (v : r.Valid) : r.Contains (BitVec.ofNat 64 i) := by
  have e := Nat.lt_of_lt_of_le h.2 v
  unfold Region.Contains
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e]
  exact h

theorem Covers.out (h : Covers r i) (v : r.Valid) (sep : r.Disjoint q) : ¬ Covers q i := by
  intro hit
  have e := Nat.lt_of_lt_of_le h.2 v
  refine sep _ (h.contains v) ?_
  unfold Region.Contains
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e]
  exact hit

theorem disjointFlip (sep : r.Disjoint q) : q.Disjoint r := fun _ a b => sep _ b a

theorem readAgree (h : ∀ j < w, m (i+j) = m' (i+j)) : readLE m i w = readLE m' i w := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn,h _ hj]

theorem Matches.read (h : Matches m r data) (valid : r.Valid) (fit : i+w ≤ r.size) (pos : 0 < w) :
    readLE m (Offset r.base i).toNat w = readLE data i w := by
  rw [Offset,offset_nat valid fit pos]
  unfold readLE
  congr 1
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn,Nat.add_assoc]
  exact h _ (by omega)

def put (m : Bytes) (a : Address) (v : Nat) := (Write.mk a.toNat 8 v).apply m

theorem putRead (fit : x < 2^64) : readLE (put m a x) a.toNat 8 = x :=
  HeapAlloc.Carve.readWritten m ⟨a.toNat,8,x⟩ (Or.inr rfl) fit

theorem putOther (no : ¬ Covers ⟨a,8⟩ i) : put m a x i = m i := by
  unfold put Write.apply
  exact if_neg no

theorem putApart {b : Address} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readLE (put m a x) b.toNat 8 = readLE m b.toNat 8 :=
  HeapAlloc.Carve.readOther m (w := ⟨b.toNat,8,0⟩) (x := ⟨a.toNat,8,x⟩) h.symm

theorem Matches.put (h : Matches m r data) (valid : r.Valid) (fit : i+8 ≤ r.size) :
    Matches (Registered.put m (Offset r.base i) x) r ((Write.mk i 8 x).apply data) := by
  intro j hj
  simp only [Registered.put,Write.apply,Offset,offset_nat valid fit (by decide : 0 < 8),
    Nat.add_assoc,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left,h j hj]

def Preserves (d : Data p) (m₀ m : Bytes) :=
  ∀ i, ¬ Covers d.b.ram i → ¬ Covers (d.b.frame p) i → m i = m₀ i

theorem frameWithin (d : Data p) : Within (d.b.frame p) (d.b.stack p) :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (show frameSize p ≤ stackLimit p from Nat.sub_le _ _) _⟩

theorem Preserves.trans (h : Preserves d m₀ m) (g : Preserves d m m') : Preserves d m₀ m' :=
  fun i a b => (g i a b).trans (h i a b)

theorem Preserves.read (h : Preserves d m₀ m) (v : r.Valid)
    (ram : d.b.ram.Disjoint r) (stack : (d.b.stack p).Disjoint r)
    (fit : inside r a w) : readLE m a.toNat w = readLE m₀ a.toNat w := by
  apply readAgree
  intro j hj
  have hit : Covers r (a.toNat+j) :=
    ⟨Nat.le_trans fit.1 (Nat.le_add_right _ _),Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) fit.2⟩
  exact h _ (hit.out v (disjointFlip ram)) (hit.out v (disjointFlip ((frameWithin d).left stack)))

theorem Preserves.input (h : Preserves d m₀ m) (fit : inside d.b.input a w) :
    readLE m a.toNat w = readLE m₀ a.toNat w :=
  h.read d.valid.request d.valid.separated.1 (disjointFlip d.valid.separated.2.2) fit

theorem Preserves.slotWrite (h : Preserves d m₀ m) (fit : i + 8 ≤ frameSize p) :
    Preserves d m₀ (put m (slot d.b p i) x) := by
  have stack := inside_offset ((frameWithin d).valid d.valid.frame) fit (by decide : 0 < 8)
  have sub : Within ⟨slot d.b p i,8⟩ (d.b.frame p) := stack
  exact fun _ a b => (putOther (fun v => b (sub.covers v))).trans (h _ a b)

theorem Preserves.ramWrite (h : Preserves d m₀ m) (fit : i + 8 ≤ d.b.extent) :
    Preserves d m₀ (put m (Offset d.b.state i) x) := by
  have sub : Within ⟨Offset d.b.state i,8⟩ d.b.ram :=
    inside_offset d.valid.state fit (by decide : 0 < 8)
  exact fun _ a b => (putOther (fun v => a (sub.covers v))).trans (h _ a b)


end Quic.HistoryReserve.Registered
