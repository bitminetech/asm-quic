import Proofs.QuicOnStreamWriteAllocKey

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in outputBytes)

variable {p : Profile} {b : Buffers} {m n orig r : Bytes} {x : Input} {v : Address}

def placed (b : Buffers) (orig r : Bytes) : Bytes :=
  fun i => if b.state.toNat ≤ i ∧ i < b.state.toNat + b.extent then r (i-b.state.toNat) else orig i

theorem placed_arena (h : b.arena.Contains v) :
    placed b orig r v.toNat = r (v.toNat - b.state.toNat) :=
  if_pos h

theorem placed_input (g : Geometry p b) (h : b.input.Contains v) :
    placed b orig r v.toNat = orig v.toNat :=
  if_neg (g.eventApart (by simp : b.arena ∈ _) v h)

theorem View.placed_view (g : Geometry p b)
    (event : ∀ v : Address, b.input.Contains v → n v.toNat = orig v.toNat)
    (arena : Mirror b.extent (view n b.state) r) :
    View b n (placed b orig r) := by
  intro v hit
  rcases hit with input|state
  · exact (event v input).trans (placed_input g input).symm
  rw [placed_arena state]
  change b.state.toNat ≤ v.toNat ∧ v.toNat < b.state.toNat + b.extent at state
  have eq := arena (v.toNat - b.state.toNat) (by omega)
  rwa [view,Nat.add_sub_of_le state.1] at eq

theorem View.arena (h : View b n (placed b orig r)) (g : Geometry p b) :
    Mirror b.extent (view n b.state) r := by
  intro i hi
  have pos : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i :=
    offset_nat g.state (d := i) (w := 1) hi (by decide)
  have hit : b.arena.Contains (b.state + BitVec.ofNat 64 i) :=
    offset_in g.state (a := b.state) (w := b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have eq := (h _ (.inr hit)).trans (placed_arena hit)
  rw [pos,Nat.add_sub_cancel_left] at eq
  exact eq

theorem View.original (h : View b n (placed b orig x.arena)) (g : Geometry p b)
    (a : Agrees b orig x) : View b n orig := by
  intro v hit
  refine (h _ hit).trans ?_
  rcases hit with input|state
  · exact placed_input g input
  rw [placed_arena state]
  change b.state.toNat ≤ v.toNat ∧ v.toNat < b.state.toNat + b.extent at state
  have eq := a.state (v.toNat - b.state.toNat) (by omega)
  rw [view,Nat.add_sub_of_le state.1] at eq
  exact eq.symm

def AfterAllocation (p : Profile) (b : Buffers) (m n : Bytes) :=
  n = outputBytes m (b.allocBuffers p)

theorem AfterAllocation.same (h : AfterAllocation p b m n)
    (state : ¬ b.arena.Contains v) (output : ¬ (Region.mk (b.output p) 8).Contains v) :
    n v.toNat = m v.toNat := by
  rw [h,outputBytes]
  exact (if_neg output).trans (if_neg state)

theorem AfterAllocation.outside (h : AfterAllocation p b m n) (g : Geometry p b)
    (away : untouched p b v) : n v.toNat = m v.toNat :=
  h.same away.1 (fun hit => away.2 (submem g.output.1 hit))

theorem AfterAllocation.stack (h : AfterAllocation p b m n) (g : Geometry p b)
    (cell : inside (b.stack p) v 8)
    (away : v.toNat + 8 ≤ (b.output p).toNat ∨ (b.output p).toNat + 8 ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have fit := Quic.StreamFree.Registered.subvalid g.stack cell
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  rw [← pos]
  apply h.same
  · exact fun bad => g.stateApart (by simp) _ bad (offset_in g.stack cell hi)
  · change ¬ ((b.output p).toNat ≤ _ ∧ _ < (b.output p).toNat + 8)
    omega

theorem AfterAllocation.result (h : AfterAllocation p b m n) (g : Geometry p b)
    (a : Agrees b orig x) (prior : View b m orig) (nz : x.offset ≠ 0)
    (amt : wordAt m (b.request p) = BitVec.ofNat 64 (16+x.count)) :
    View b n (placed b orig (x.allocation.after x.arena)) ∧
    wordAt n (b.output p) = BitVec.ofNat 64 x.chunk := by
  have got : AllocBytes b p x n := by
    rw [h]
    exact (prior.transfer g a).allocated g nz amt
  exact ⟨View.placed_view g (fun v hit =>
    (h.outside g (g.eventProtected hit)).trans (prior v (.inl hit))) got.2,got.1⟩

end Quic.OnStreamWrite.Registered
