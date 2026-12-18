import Proofs.QuicOnStreamWritePlacement

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m n orig r : Bytes} {v u : Address} {d w : Nat} {x : Input}

structure Field (b : Buffers) (v : Address) (d : Nat) : Prop where
  span : d + 8 ≤ b.extent
  hit : inside b.arena v 8
  aligned : v.toNat % 8 = 0
  pos : v.toNat = b.state.toNat + d

theorem Geometry.field (g : Geometry p b) (eq : v = b.state + BitVec.ofNat 64 d)
    (span : d + 8 ≤ b.extent) (al : d % 8 = 0) : Field b v d := by
  subst v
  have pos : (b.state + BitVec.ofNat 64 d).toNat = b.state.toNat + d :=
    offset_nat g.state span (by decide)
  exact ⟨span,inside_offset g.state span (by decide),by have := g.stateAlign; omega,pos⟩

theorem Field.fit (f : Field b v d) (g : Geometry p b) : v.toNat + 8 ≤ 2^64 :=
  subvalid g.state f.hit

theorem Field.read (f : Field b v d) (g : Geometry p b)
    (h : View b m (placed b orig r)) :
    wordAt m v = BitVec.ofNat 64 (readLE r d 8) := by
  rw [wordAt,f.pos]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  rw [Nat.add_assoc]
  exact h.arena g _ (by have := f.span; omega)

def StackSame (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ u, inside (b.stack p) u 8 → wordAt n u = wordAt m u

theorem StackSame.trans {l : Bytes} (a : StackSame p b m n) (c : StackSame p b n l) :
    StackSame p b m l := fun u hit => (c u hit).trans (a u hit)

theorem stack_same (g : Geometry p b)
    (h : ∀ v : Address, (b.stack p).Contains v → n v.toNat = m v.toNat) :
    StackSame p b m n := by
  intro u cell
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have fit : (Region.mk u 8).Valid := subvalid g.stack cell
  have pos : (u + BitVec.ofNat 64 i).toNat = u.toNat + i :=
    offset_nat fit (w := 1) hi (by decide)
  rw [← pos]
  exact h _ (offset_in g.stack cell hi)

theorem Field.store (f : Field b v d) (g : Geometry p b)
    (h : View b m (placed b orig r)) (small : w < 2^64)
    (mem : n = written m v (BitVec.ofNat 64 w)) :
    View b n (placed b orig ((Write.mk d 8 w).apply r)) ∧ StackSame p b m n := by
  rw [mem,written,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have same (u : Address) (away : ¬ b.arena.Contains u) :
      (Write.mk v.toNat 8 w).apply m u.toNat = m u.toNat :=
    if_neg (fun bad => away (submem f.hit bad))
  refine ⟨View.placed_view g ?_ ?_,stack_same g (fun u hit =>
    same _ (fun bad => g.stateApart (by simp) u bad hit))⟩
  · intro u hit
    exact (same u (g.eventApart (by simp) u hit)).trans
      ((h u (.inl hit)).trans (placed_input g hit))
  · intro i hi
    rw [f.pos]
    change (Write.mk (b.state.toNat+d) 8 w).apply m (b.state.toNat+i) = _
    simp only [Write.apply, Nat.add_le_add_iff_left, Nat.add_assoc, Nat.add_lt_add_iff_left,
      Nat.add_sub_add_left]
    split
    · rfl
    · exact h.arena g i hi

def chunkPtr (b : Buffers) (x : Input) := b.state + BitVec.ofNat 64 x.chunk

theorem Agrees.chunkFields (h : Agrees b m x) (g : Geometry p b) (room : Space x) :
    Field b (chunkPtr b x) x.chunk ∧ Field b (chunkPtr b x + 8) (x.chunk+8) := by
  have := room.aligned
  have := room.fits
  have := h.extent
  exact ⟨g.field rfl (by omega) room.aligned,g.field
    (by rw [chunkPtr,BitVec.ofNat_add,BitVec.add_assoc]; rfl) (by omega) (by omega)⟩

theorem Agrees.smallCount (h : Agrees b m x) : x.count < 2^64 := by
  have := h.eventBound
  have := h.valid.payload
  omega

end Quic.OnStreamWrite.Registered
