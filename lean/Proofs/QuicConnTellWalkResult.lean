import Expected.QuicConnTellChain
import Proofs.QuicConnTellVisitResult
import Proofs.QuicConnTellEmission
import Proofs.QuicConnTellPublic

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


variable {calls : Calls p} {z : VisitLinks p} {u : Bytes}

def Kept (p : Profile) (b : Buffers) (m t : Bytes) (first last : Nat) : Prop :=
  ∀ v : Address, ¬ b.state.Contains v → ¬ (b.scratch p).Contains v →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+first) ∨ b.actions.toNat+(24+last) ≤ v.toNat) →
    t v.toNat = m v.toNat

theorem Kept.list (g : Geometry p b) {first last : Nat} (h : Kept p b m t first last)
    {v : Address} (hit : b.list.Contains v)
    (head : v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat)
    (body : v.toNat < b.actions.toNat+(24+first) ∨ b.actions.toNat+(24+last) ≤ v.toNat) :
    t v.toNat = m v.toNat :=
  h v (fun bad => (List.pairwise_cons.mp g.apart).1 _ (by simp) v bad hit)
    (fun bad => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v hit
      (submem (Geometry.scratchStack p b) bad)) head body

theorem Kept.prefix (g : Geometry p b) {first last start : Nat} (h : Kept p b m t first last)
    {ys : List UInt8} (data : byteRun m (b.actions.toNat+(24+start)) ys)
    (length : first = start+ys.length) (fit : 24+first ≤ b.capacity) :
    byteRun t (b.actions.toNat+(24+start)) ys := by
  apply data.keep
  intro i lo hi
  have bound : b.actions.toNat+b.capacity ≤ 2^64 := g.list
  have eq : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hit : b.list.Contains (BitVec.ofNat 64 i) := by
    simp only [Region.Contains,Buffers.list,eq];omega
  have pass := h.list g hit (.inr (by rw [eq];omega)) (.inl (by rw [eq];omega))
  rwa [eq] at pass

theorem Kept.join {i j k : Nat} (left : Kept p b m u i j) (right : Kept p b u t j k)
    (a : i ≤ j) (d : j ≤ k) : Kept p b m t i k := by
  intro v state scratch head body
  exact (right v state scratch head (by omega)).trans (left v state scratch head (by omega))

structure WalkResult (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (m t : Bytes) (q : Request) (c : Cursor) (prior : List Nat) (xs : List Stream)
    (tx : Nat → List Nat) : Prop where
  last : ∃ ids, Nonempty (Walking b t q (visit q c xs).cursor ids [] tx)
  edit : Chain p b calls z tx q c prior xs m t
  bytes : byteRun t (b.actions.toNat+(24+c.count)) (visit q c xs).bytes
  keep : Kept p b m t c.count (visit q c xs).cursor.count

theorem Walking.stop (src : Walking b m q c prior [] tx) :
    WalkResult p b calls z m m q c prior [] tx :=
  ⟨⟨prior,⟨src⟩⟩,by rw [Chain];exact fun _ _ => rfl,by simp [visit,byteRun],fun _ _ _ _ _ => rfl⟩

theorem VisitResult.join {src : Walking b m q c prior (x::xs) tx}
    (one : VisitResult p b calls z m u q c prior x xs tx src) (g : Geometry p b)
    (tail : WalkResult p b calls z u t q (advance (outcome q c x))
      (survived prior x (outcome q c x)) xs tx) :
    WalkResult p b calls z m t q c prior (x::xs) tx := by
  let r := outcome q c x
  have step : StreamTell.Preserved (call q x) (prepare c x) r :=
    StreamTell.conservation _ _ src.valid.aligned src.valid.peerLimit rfl rfl
  have size : r.count = c.count + (StreamTell.encoded (call q x) r).length := step.count
  have cap : q.extent = b.capacity := by rw [← src.request];rfl
  have fit : 24+r.count ≤ b.capacity := cap ▸ one.next.valid.count
  have small : c.count ≤ r.count := by rw [size];omega
  have ok := visitBound q (advance r) xs step.aligned step.limit.2
  have large : r.count ≤ (visit q (advance r) xs).cursor.count := by
    rw [ok.count];exact Nat.le_add_right _ _
  refine ⟨tail.last,?_,?_,Kept.join one.keep tail.keep small large⟩
  · rw [Chain];exact ⟨u,one.edit,tail.edit⟩
  · apply byteRun.append (tail.keep.prefix g one.bytes size fit)
    have atNext : b.actions.toNat+(24+c.count)+(StreamTell.encoded (call q x) r).length =
        b.actions.toNat+(24+(advance r).count) := by
      change _ = b.actions.toNat+(24+r.count)
      rw [size];omega
    rw [atNext];exact tail.bytes

theorem survivedBound {n : Nat} (h : prior.length ≤ n) :
    (survived prior x out).length ≤ n+1 := by
  unfold survived
  split
  · omega
  · rw [List.length_append,List.length_singleton];omega

theorem budgetBound {n : Nat} (h : prior.length ≤ n) :
    visitBudget prior.length x tx ≤ visitBudget n x tx := by
  unfold visitBudget;omega

theorem maskBlocks (blocks : List Nat) (r : StreamTell.State) :
    releasedBlocks blocks r.mask = releasedBlocks blocks r := by
  simp only [releasedBlocks,StreamTell.State.mask,List.map_map]
  rfl

theorem maskIndices (ys : List Stream) :
    (ys.map Stream.mask).map Stream.index = ys.map Stream.index := by
  rw [List.map_map];rfl

end Quic.ConnTell.Registered
