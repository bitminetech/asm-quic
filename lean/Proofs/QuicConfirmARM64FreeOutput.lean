import Proofs.QuicStreamDropRxARM64CalleeFrame
import Expected.QuicConfirmARM64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicConfirmARM64FreeTotal
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)
open Quic.DiscardSpace (Same)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a s}

theorem FreeEffect.effect (w : FreeEffect d h heap t) (e : Loaded l a) :
    Same (buffers a).extent (arena a t) (HeapFree.after heap (freePayload a s)) ∧
    ∀ v : Address, ¬ (buffers a).ram.Contains v → (bytes t.mem) v.toNat = (bytes s.mem) v.toNat := by
  let b := HeapFree.ARM64.buffers (d.load Site.tls).actualEntry (h.invocation heap)
  let p := buffers a
  let m := bytes s.mem
  have st : b.state = p.state := congrArg HeapFree.Registered.Buffers.state (h.args e d heap)
  have src : b.offset = p.freeArg os.profile := congrArg HeapFree.Registered.Buffers.offset (h.args e d heap)
  have size : b.extent = p.extent := rfl
  have view : ∀ i < p.extent, HeapFree.Registered.stateBytes m b i = arena a s i := by
    unfold HeapFree.Registered.stateBytes
    rw [st];exact fun _ _ => rfl
  have off : HeapFree.Registered.offsetWord m b = freePayload a s := by
    unfold HeapFree.Registered.offsetWord
    rw [src];rfl
  have out : bytes t.mem = HeapFree.Registered.outputBytes m b (StreamDropRx.viewHeap heap view) := w.memory
  constructor
  · intro i hi
    change (bytes t.mem) (p.state.toNat + i) = _
    rw [out,HeapFree.Registered.outputBytes]
    have valid : b.state.toNat ≤ p.state.toNat + i ∧ p.state.toNat + i < b.state.toNat + b.extent := by
      rw [st,size];exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
    rw [if_pos valid,show p.state.toNat + i-b.state.toNat = i by rw [st,Nat.add_sub_cancel_left],off]
    exact StreamDropRx.viewAfter heap view _ i hi
  · intro v outside
    rw [out,HeapFree.Registered.outputBytes]
    exact if_neg (fun hit => outside (by rw [st,size] at hit; exact hit))

theorem FreeEffect.frame (w : FreeEffect d h heap t) (e : Loaded l a) (z : FreeEnv a d) :
    MemoryFrame (buffers a).ram.Contains s.mem t.mem := by

  let b := HeapFree.ARM64.buffers (d.load Site.tls).actualEntry (h.invocation heap)
  have lease : HeapFree.Registered.Leases b HeapFree.ARM64.image.length 0 := by
    unfold b
    rw [h.args e d heap,← show os.profile.stack = 0 by cases os <;> rfl]
    exact free_leases e.geometry (initial_align e) z.text
  have proof := StreamDropRx.ARM64.callee_memory (p := b) w.run.1 (h.code z) lease w.scope
  have same : b.stateRegion = (buffers a).ram :=
    congrArg HeapFree.Registered.Buffers.stateRegion (h.args e d heap)
  rw [same] at proof
  exact ⟨proof.outside,proof.perm,proof.readable⟩

end Quic.Confirm.Machine.ARM64
