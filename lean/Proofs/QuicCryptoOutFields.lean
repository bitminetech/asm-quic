import Proofs.QuicCryptoOutAfter
import Proofs.QuicCryptoOutPayload

namespace Quic.CryptoOut.Registered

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
    (h : Mirror b.extent (view m b.state) r) (small : w < 2^64)
    (mem : n = written m v (BitVec.ofNat 64 w)) :
    Mirror b.extent (view n b.state) ((Write.mk d 8 w).apply r) ∧ StackSame p b m n := by
  rw [mem,written,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have same (u : Address) (away : ¬ b.arena.Contains u) :
      (Write.mk v.toNat 8 w).apply m u.toNat = m u.toNat :=
    if_neg (fun bad => away (submem f.hit bad))
  refine ⟨?_,stack_same g (fun u hit =>
    same _ (fun bad => g.stateApart (by simp) u bad hit))⟩
  · intro i hi
    rw [f.pos]
    change (Write.mk (b.state.toNat+d) 8 w).apply m (b.state.toNat+i) = _
    simp only [Write.apply, Nat.add_le_add_iff_left, Nat.add_assoc, Nat.add_lt_add_iff_left,
      Nat.add_sub_add_left]
    split
    · rfl
    · exact h i hi



theorem Agrees.slots (a : Agrees b orig x) (geo : Geometry p b) :
    Field b (b.state + BitVec.ofNat 64 x.request.slot) x.request.slot ∧
    Field b (b.state + BitVec.ofNat 64 x.request.slot+8) (x.request.slot+8) ∧
    Field b (b.state + BitVec.ofNat 64 x.request.slot+16) (x.request.slot+16) := by
  obtain ⟨v⟩ := a.valid
  have al := v.layout.slotAligned
  have f := fields v.layout
  have sz := a.extent
  refine ⟨geo.field rfl (by omega) al,geo.field ?_ (by omega) (by omega),
    geo.field ?_ (by omega) (by omega)⟩
  all_goals rw [BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem installFields (a : Agrees b orig x) (geo : Geometry p b)
    (missing : x.payload = 0) (data : Mirror b.extent (view m b.state) x.acquired)
    (sz : x.size ≤ 2^64)
    (mem : n = written (written (written m (b.state + BitVec.ofNat 64 x.request.slot)
      (BitVec.ofNat 64 x.allocation.payload)) (b.state + BitVec.ofNat 64 x.request.slot+8) 0)
      (b.state + BitVec.ofNat 64 x.request.slot+16) 0) :
    Mirror b.extent (view n b.state) x.prepared ∧ StackSame p b m n := by
  obtain ⟨v⟩ := a.valid
  obtain ⟨s0,s1,s2⟩ := a.slots geo
  obtain ⟨d0,k0⟩ := s0.store geo data (Input.allocationBound v sz) rfl
  obtain ⟨d1,k1⟩ := s1.store geo d0 (w := 0) (by decide) rfl
  obtain ⟨d2,k2⟩ := s2.store geo d1 (w := 0) (by decide) mem
  rw [Input.prepared,if_pos missing]
  exact ⟨d2,(k0.trans k1).trans k2⟩

end Quic.CryptoOut.Registered
