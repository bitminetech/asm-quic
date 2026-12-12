import Proofs.QuicHeapAllocX86Tail
import Proofs.QuicHeapAllocX86Memory

namespace Quic.HeapAlloc.X86_64
open X86 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 5000

def entryTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0, 7, some (.read, p.state + 952, 8)⟩,
   ⟨addr p.entry 7, 3, some (.read, p.requested, 8)⟩,
   ⟨addr p.entry 10, 4, none⟩, ⟨addr p.entry 14, 3, none⟩,
   ⟨addr p.entry 17, 6, none⟩]

def failureTail (p : Buffers) : List Event :=
  [⟨addr p.entry 218, 2, none⟩, ⟨addr p.entry 220, 3, some (.write, p.payload, 8)⟩,
   ⟨addr p.entry 223, 2, none⟩, ⟨addr p.entry 225, 1, some (.read, p.stack, 8)⟩]

theorem input_values {profile : Profile} {load : Load profile} {a : Invocation}
    (entry : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
    (a.initial.mem.readSize .q (p.state + 952)).toNat = blockBytes h.top ∧
    (a.initial.mem.readSize .q p.requested).toNat = requestWord (bytes a.initial.mem) p := by
  dsimp only
  intro h
  let p := buffers load.actualEntry a
  have bound : 952 + 8 ≤ p.extent := by
    have full := h.containsHeap
    change fixedBytes ≤ h.start ∧ h.start + blockBytes h.top ≤ p.extent at full
    simp only [fixedBytes] at full
    omega
  have scope := stateFits entry.leases bound (by decide)
  have endSize := fits_top entry.leases (Or.inl scope)
  have addrNat : (p.state + 952).toNat = p.state.toNat + 952 :=
    offset_nat (entry.leases.valid (buffers load.actualEntry a).stateRegion (by simp)) bound (by decide)
  have sizeNat := le8 a.initial.mem (p.state + 952) endSize
  rw [addrNat] at sizeNat
  have endReq : p.requested.toNat + 8 ≤ 2^64 :=
    entry.leases.valid (buffers load.actualEntry a).requestRegion (by simp)
  refine ⟨sizeNat.symm.trans ?_, (le8 _ _ endReq).symm⟩
  unfold readLE stateBytes at *
  have same : (fun j : Fin 8 => bytes a.initial.mem (p.state.toNat + 952 + j.val)) =
      fun j : Fin 8 => bytes a.initial.mem (p.state.toNat + (heapSizeField + j.val)) := by
    funext j
    rw [show heapSizeField = 952 by rfl, Nat.add_assoc]
  rw [same]
  exact h.size

theorem oversized_steps {profile : Profile} {load : Load profile} {a : Invocation}
    (entry : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
    blockBytes h.top < requestWord (bytes a.initial.mem) p + 16 →
    ∃ t, Steps p.entry (entryTrace p ++ failureTail p) a.initial t ∧
      t.rip = returnPC load ∧ t.regs.rax = 0 ∧
      t.mem = a.initial.mem.writeSize .q p.payload 0 ∧
      t.regs.rsp = p.stack + 8 ∧ t.ms = none ∧
      (∀ r, preserved r → t.regs.get r = a.initial.regs.get r) := by
  dsimp only
  intro heap oversized
  let base := load.actualEntry
  let p := buffers base a
  let s := entryPrefix base a.initial
  let u := guarded base s true
  let z := zeroAt u .rsi (addr base 220)
  let out := payloadStore z (addr base 223)
  let t := returnState (zeroAt out .rax (addr base 225))
  have words := input_values entry heap
  have minimum := block_min heap.minimum
  have guard : s.regs.rax.toNat < s.regs.rsi.toNat := by
    change (a.initial.mem.readSize .q (p.state + 952) - 16).toNat <
      (a.initial.mem.readSize .q p.requested).toNat
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, words.1]; change 16 ≤ _; omega), words.1, words.2]
    change blockBytes heap.top - 16 < requestWord (bytes a.initial.mem) p
    change blockBytes heap.top < requestWord (bytes a.initial.mem) p + 16 at oversized
    omega
  have run₁ := entry_prefix entry
  have run₂ := check_large (s := s) entry.image entry.live rfl (entry.canonicalCode 218 (by decide))
  rw [decide_eq_true guard] at run₂
  have run₃ := emptyToStore (s := u) entry.image entry.live rfl
  have scope : inside p.payloadRegion p.payload 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ret : p.continuation = returnPC load := by
    obtain ⟨_, _, _, _, same, _, _, _, _⟩ := entry.linked
    exact same
  have readAfter : out.mem.readSize .q p.stack = returnPC load :=
    (write_lease entry.leases _ _ .q 0 (Or.inr scope) rfl).trans ret
  have run₄ := storeToReturn (s := z) entry.image entry.live rfl
    (leases_no_code entry.leases (Or.inr scope)) (show canonical (out.mem.readSize .q p.stack) = true by
      rw [readAfter]
      exact entry.canonicalReturn)
  have trace := steps_append run₁ (steps_append run₂ (steps_append run₃ run₄))
  refine ⟨t, trace, readAfter, rfl, rfl, rfl, entry.live, ?_⟩
  intro r saved
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.HeapAlloc.X86_64
