import Proofs.QuicPeerStreamInner
import Expected.QuicPeerStreamEntry
import Proofs.QuicPeerStreamProgress

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

variable {layout : Layout} {m : Bytes} {xs : List Nat}

theorem lookupWord (g : Geometry p b) :
    inside (b.stack p) (b.lookupOut p) 8 ∧
    (b.lookupOut p).toNat = (b.localBase p).toNat + 8 ∧ (b.lookupOut p).toNat % 8 = 0 := by
  have r : (Region.mk (b.localBase p) 24).Valid := subvalid g.stack (localInside g)
  have eq : (b.lookupOut p).toNat = (b.localBase p).toNat + 8 :=
    offset_nat r (d := 8) (w := 8) (by exact Nat.le_add_left _ _) (by decide)
  have := g.locals.2.2
  exact ⟨subinside (localInside g) (inside_offset r (d := 8) (by exact Nat.le_add_left _ _)
    (by decide)),eq,by omega⟩

theorem headInside (g : Geometry p b) (h : StreamFree.Bounds layout.base b.extent) :
    inside b.arena (streamHead b layout) 8 := by
  have root := h.root_fit.2.1
  have far := h.extent
  exact inside_offset g.state (d := layout.base.root) (by change _ ≤ b.extent; omega) (by decide)

theorem lookupSpace (g : Geometry p b) (h : StreamFree.Bounds layout.base b.extent)
    (id : EthLib.Networking.Quic.Varint) (xs : List Nat) (m : Bytes) :
    StreamFind.Registered.Extents p (lookupKey p b layout id xs m) := by
  have out := (lookupWord g).1
  have head := headInside g h
  have query : inside b.input (b.request+8) 8 :=
    inside_offset g.event (d := 8) (by exact Nat.le_refl _) (by decide)
  have text : b.lookupCode p ∈ b.images p := List.mem_cons_of_mem _ List.mem_cons_self
  have stack : inside (b.stack p) (b.childSP p) p.stack := Geometry.inStack g.nested
  have start := h.root_fit
  have extent := h.extent
  unfold fixedBytes at start
  refine ⟨g.state,?_,subvalid g.state head,subvalid g.event query,subvalid g.stack out,?_,
    g.executable text,?_,?_,?_,?_,?_,?_,?_⟩
  · change 936 ≤ b.extent
    omega
  · intro e
    rw [e] at stack
    exact subvalid g.stack stack
  · exact fun x a f => g.stateApart (by simp) x f (submem out a)
  · exact fun x a f => g.stateApart (by simp) x (submem head f) (submem out a)
  · exact fun x a f => g.eventApart (by simp) x (submem query f) (submem out a)
  · intro v a f
    have lo : (b.lookupOut p).toNat ≤ v.toNat := a.1
    have hi : v.toNat < (b.childSP p).toNat + p.stack := f.2
    have := (lookupWord g).2.1
    have := g.locals.2.1
    have := g.child_nat
    have := g.fp_nat
    have := g.below
    unfold writable at *
    omega
  · exact fun x a f => g.stackApart text x (submem out a) f
  · intro i j hi hj eq
    have access : inside (b.lookupCode p) b.lookup (StreamFind.fetchImage p).length :=
      ⟨Nat.le_refl _, Nat.le_refl _⟩
    have h1 := offset_in (g.executable text) access hi
    have h2 := offset_in g.stack out hj
    exact g.stackApart text _ h2 (eq ▸ h1)
  · intro i hi eq
    have access : inside (b.lookupCode p) b.lookup (StreamFind.fetchImage p).length :=
      ⟨Nat.le_refl _, Nat.le_refl _⟩
    have h1 := offset_in (g.executable text) access hi
    have dis : (b.code p).Disjoint (b.lookupCode p) :=
      (List.pairwise_cons.mp g.images_apart).1 _ List.mem_cons_self
    change b.lookup + BitVec.ofNat 64 i = b.lookupRet p at eq
    exact dis _ (lookupInside g) (eq ▸ h1)

end Quic.PeerStream.Registered
