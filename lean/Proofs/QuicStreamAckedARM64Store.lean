import Proofs.QuicStreamAckedARM64Reset
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem arena_store (p : Buffers) (m : Memory) (valid : p.ram.Valid)
    {off value : Nat} (fit : off + 8 ≤ p.extent) (small : value < 2^64) :
    stateBytes (bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0, p.state, 0, 0, 0, 0, p.extent⟩
  have formula := Quic.HeapAlloc.ARM64.state_write64_word (p := q) m off value valid fit small
  have relocated := Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off, 8, value⟩]
  change stateBytes ((Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m)) p = _
    at relocated
  rw [show bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value)) =
    (Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m) from formula]
  exact relocated


def durable (i : Nat) := i + 8 ≤ 96 ∧ (i + 8 ≤ 64 ∨ 88 ≤ i)

theorem Saved.transport {m u : Memory} {v : Address} (h : Saved p s v m)
    (keep : ∀ i, durable i → u.read64 (slot p i) = m.read64 (slot p i)) : Saved p s v u := by
  constructor
  · constructor
    · exact (keep 0 ⟨by decide,by decide⟩).trans h.saved29
    · exact (keep 8 ⟨by decide,by decide⟩).trans h.saved30
    · exact (keep 16 ⟨by decide,by decide⟩).trans h.saved19
    · exact (keep 24 ⟨by decide,by decide⟩).trans h.saved20
    · exact (keep 32 ⟨by decide,by decide⟩).trans h.saved21
    · exact (keep 40 ⟨by decide,by decide⟩).trans h.saved22
    · exact (keep 48 ⟨by decide,by decide⟩).trans h.saved23
    · exact (keep 56 ⟨by decide,by decide⟩).trans h.saved24
  · exact (keep 88 ⟨by decide,by decide⟩).trans h.offset

theorem Saved.stateWrite {m u : Memory} {v : Address} (h : Saved p s v m)
    (g : Geometry os.profile p) (w : MemoryFrame p.ram.Contains m u) :
    Saved p s v u := by
  apply h.transport
  intro i fit
  apply w.read64
  intro j hj hit
  apply g.stateApart _ hit
  apply offset_in g.stackValid _ hj
  exact g.stack_read (frameScope g i 8 fit.1 (by decide))

theorem write_field (e : Loaded l a) (m : Memory) (d : Nat) (fit : d + 8 ≤ 352)
    (v : Address) :
    let p := buffers a
    let u := m.write64 (streamPtr a + BitVec.ofNat 64 d) v
    MemoryFrame p.ram.Contains m u ∧
      stateBytes (bytes u) p =
        (Write.mk ((input a).stream+d) 8 v.toNat).apply (stateBytes (bytes m) p) := by
  have space := stream_scope e d 8 fit (by decide)
  have bound : (input a).stream+d+8 ≤ (buffers a).extent := by have := slot_fit a; omega
  constructor
  · exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid space hi
  · dsimp only
    rw [streamAddr]
    have result := arena_store (buffers a) m e.geometry.stateValid bound v.isLt
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at result
    exact result

theorem header_after_flag (m : Bytes) (s : Nat) (v : Address) :
    readWord ((Write.mk (s+48) 8 v.toNat).apply m) (s+200) = readWord m (s+200) := by
  apply read_same
  intro i ge _
  unfold Write.apply
  dsimp only
  rw [if_neg (by omega)]

end Quic.StreamAcked.ARM64
