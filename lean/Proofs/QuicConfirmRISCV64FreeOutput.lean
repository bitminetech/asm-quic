import Expected.QuicConfirmRISCV64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicConfirmRISCV64FreeTotal
import Proofs.QuicConfirmGeometry

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)
open Quic.DiscardSpace (Same)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a s}

theorem FreeEffect.effect (w : FreeEffect d h heap t) (e : Loaded l a) :
    Same (buffers a).extent (arena a t) (HeapFree.after heap (freePayload a s)) ∧
    ∀ v : Address, ¬ (buffers a).ram.Contains v → (bytes a t) v.toNat = (bytes a s) v.toNat := by
  let b := HeapFree.RISCV64.buffers (d.load Site.tls).actualEntry (h.invocation heap)
  let p := buffers a
  let m := bytes a s
  have st : b.state = p.state := congrArg HeapFree.Registered.Buffers.state (h.args e d heap)
  have src : b.offset = p.freeArg .linuxRV := congrArg HeapFree.Registered.Buffers.offset (h.args e d heap)
  have size : b.extent = p.extent := rfl
  have view : ∀ i < p.extent, HeapFree.Registered.stateBytes m b i = arena a s i := by
    unfold HeapFree.Registered.stateBytes
    rw [st];exact fun _ _ => rfl
  have off : HeapFree.Registered.offsetWord m b = freePayload a s := by
    unfold HeapFree.Registered.offsetWord
    rw [src];rfl
  have out : bytes a t = HeapFree.Registered.outputBytes m b (StreamDropRx.viewHeap heap view) := w.memory
  constructor
  · intro i hi
    change (bytes a t) (p.state.toNat + i) = _
    rw [out,HeapFree.Registered.outputBytes]
    have valid : b.state.toNat ≤ p.state.toNat + i ∧ p.state.toNat + i < b.state.toNat + b.extent := by
      rw [st,size];exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
    rw [if_pos valid,show p.state.toNat + i-b.state.toNat = i by rw [st,Nat.add_sub_cancel_left],off]
    exact StreamDropRx.viewAfter heap view _ i hi
  · intro v outside
    rw [out,HeapFree.Registered.outputBytes]
    exact if_neg (fun hit => outside (by rw [st,size] at hit; exact hit))

theorem FreeEffect.frame (w : FreeEffect d h heap t) (e : Loaded l a) :
    MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) := by
  exact (w.effect e).2

end Quic.Confirm.Machine.RISCV64
