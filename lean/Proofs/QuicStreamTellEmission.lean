import Proofs.QuicStreamTellByteRun

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address)

structure Emission (b : Buffers) (m t : Bytes) (count n : Nat) : Prop where
  enough : 24+count+n ≤ b.capacity
  used : wordAt t (b.actions+16) = BitVec.ofNat 64 (count+n)
  outside : ∀ i, (i < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ i) →
    (i < b.actions.toNat+(24+count) ∨ b.actions.toNat+(24+count)+n ≤ i) → t i = m i

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n : Nat}
    {v w : Address} {q : Request} {s : State}

theorem ListReady.emit (data : ListReady b m count n) (g : Geometry p b) (kind : Address) :
    Emission b m (posted b m kind count n) count n := by
  have fit := data.enough
  have size := g.size
  have addr : (b.actions+16).toNat = b.actions.toNat + 16 :=
    offset_nat (subvalid g.list g.headerInside) (d := 16) (w := 8) (by dsimp;decide) (by decide)
  refine ⟨fit,?_,?_⟩
  · have bound : (b.actions+16).toNat + 8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 16) (by decide))
    apply actionWord bound (by omega)
    intro i hi
    have eq : (address (b.actions+16) i).toNat = (b.actions+16).toNat+i :=
      offset_nat (r := ⟨b.actions+16,8⟩) bound (w := 1) hi (by decide)
    rw [eq,addr,Nat.add_assoc,postedNat g (by omega)]
    simp only [Action.stateByte,actionCommit]
    rw [if_pos (by omega),Nat.add_sub_cancel_left]
  · intro i h₁ h₂
    unfold posted
    split
    · rename_i hit
      simp only [Action.stateByte,actionCommit]
      rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_of_le hit.1]
    · rfl

theorem Emission.write (em : Emission b m t count n) (g : Geometry p b)
    (dst : b.actions.toNat + (24+count) ≤ v.toNat)
    (end' : v.toNat + 8 ≤ b.actions.toNat + (24+count)+n) (w : Address) :
    Emission b m (written t v w) count n := by
  refine ⟨em.enough,?_,?_⟩
  · refine (sameWord (subvalid g.list (g.headerRead (d := 16) (by decide)))
      (v := b.actions+16) ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans em.used
    intro x hit
    have addr : (b.actions+16).toNat = b.actions.toNat + 16 :=
      offset_nat (subvalid g.list g.headerInside) (d := 16) (w := 8) (by dsimp;decide) (by decide)
    simp only [Region.Contains] at hit
    change (b.actions+16).toNat ≤ x.toNat ∧ x.toNat < (b.actions+16).toNat+8 at hit
    exact if_neg (by dsimp;omega)
  · intro i h₁ h₂
    exact (if_neg (by dsimp;omega) : written t v w i = t i).trans (em.outside _ h₁ h₂)

theorem Emission.header (em : Emission b m t count n) (g : Geometry p b)
    {d : Nat} (low : d+8 ≤ 16) :
    wordAt t (b.actions+BitVec.ofNat 64 d) = wordAt m (b.actions+BitVec.ofNat 64 d) := by
  have addr : (b.actions+BitVec.ofNat 64 d).toNat = b.actions.toNat + d :=
    offset_nat (subvalid g.list g.headerInside) (w := 8) (by dsimp;omega) (by decide)
  apply sameWord (subvalid g.list (g.headerRead (d := d) (by omega))) ⟨Nat.le_refl _,Nat.le_refl _⟩
  intro x hit
  simp only [Region.Contains] at hit
  exact em.outside _ (by omega) (by omega)

theorem Emission.source {e : Notice} (em : Emission b m t s.count e.size) (g : Geometry p b)
    (src : RoomSource b m q s) : RoomSource b t q (append s e) := by
  have fit := em.enough
  have lim := g.size
  refine ⟨src.extent,by dsimp [append];omega,?_,(em.header g (d := 8) (by decide)).trans src.offset,?_,src.bound⟩
  · have z := em.header g (d := 0) (by decide)
    simpa using (congrArg BitVec.toNat z).trans (by simpa using src.size)
  · rw [em.used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl

end Quic.StreamTell.Registered
