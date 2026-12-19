import Expected.QuicCryptoOutLayout
import Proofs.QuicHeapAllocRebuild

namespace Quic.CryptoOut
open Quic.HeapAlloc
open Quic.HeapAlloc.Carve

variable {mem : Bytes} {extent : Nat} {h : Heap mem extent} {q : Request}

theorem fields (e : Layout h q) :
    fixedBytes ≤ q.slot ∧ q.slot + 24 ≤ q.transcript ∧
    q.transcript + 8 + TlsAppend.capacity ≤ extent := by
  obtain ⟨t, ht, _, pos, len⟩ := e.transcript
  have := (h.headers t ht).2.2.2.1
  have := h.containsHeap.2
  have := e.beforeHeap
  exact ⟨e.afterHeader, by omega, by omega⟩

structure SafePayload (h : Heap mem extent) (q : Request) (p : Nat) : Prop where
  positive : 0 < p
  after : h.start + headerBytes ≤ p
  bound : p + room ≤ extent
  apart : p + room ≤ q.transcript ∨ q.transcript + 8 + TlsAppend.capacity ≤ p

theorem reuse (e : Layout h q) (existsBuffer : readLE mem q.slot 8 ≠ 0) :
    SafePayload h q (readLE mem q.slot 8) := by
  obtain ⟨s, hs, _, pos, len, apart⟩ := e.existing existsBuffer
  have := (h.headers s hs).2.2.2.1
  have := h.containsHeap.2
  exact ⟨by omega, by omega, by omega, apart⟩

theorem fresh (e : Layout h q) {want order base : Nat}
    (pick : HeapAlloc.select mem (blockBytes h.top) room = some (want,order,base)) :
    SafePayload h q (HeapAlloc.result mem room).payload := by
  obtain ⟨t, ht, live, loc, size⟩ := e.transcript
  obtain ⟨_, pos, len⟩ := current h pick
  have ch := choose (h := h) pick
  have apart := separate h ht ch.found (by rintro rfl; cases live)
  have bound := (h.headers _ ch.found).2.2.2.1
  have le : blockBytes want ≤ blockBytes order := Nat.pow_le_pow_right (by decide) ch.le
  have := h.containsHeap.2
  unfold Apart at apart
  simp only [source] at apart bound
  unfold headerBytes at *
  exact ⟨by omega, by unfold headerBytes; omega, by omega, by omega⟩

theorem allocationFrame (e : Layout h q) {want order base : Nat}
    (pick : HeapAlloc.select mem (blockBytes h.top) room = some (want,order,base))
    (i : Nat) (field : (q.slot ≤ i ∧ i < q.slot + 24) ∨
      (q.transcript ≤ i ∧ i < q.transcript + 8 + TlsAppend.capacity)) :
    (HeapAlloc.result mem room).after mem i = mem i := by
  rcases field with slot | tls
  · exact unchanged h pick (Nat.le_trans e.afterHeader slot.1) (Nat.lt_of_lt_of_le slot.2 e.beforeHeap)
  obtain ⟨t, ht, live, loc, size⟩ := e.transcript
  apply payloadKept h pick
  exact ⟨t, ht, live, by unfold Payload; omega⟩

theorem onSuccess (e : Layout h q) (ok : (HeapAlloc.result mem room).payload ≠ 0) :
    SafePayload h q (HeapAlloc.result mem room).payload ∧
      ∀ i, (q.slot ≤ i ∧ i < q.slot + 24) ∨
        (q.transcript ≤ i ∧ i < q.transcript + 8 + TlsAppend.capacity) →
          (HeapAlloc.result mem room).after mem i = mem i := by
  cases pick : HeapAlloc.select mem (blockBytes h.top) room with
  | none => simp [HeapAlloc.result, h.size, pick] at ok
  | some choice =>
    obtain ⟨want,order,base⟩ := choice
    exact ⟨fresh e pick, allocationFrame e pick⟩

end Quic.CryptoOut
