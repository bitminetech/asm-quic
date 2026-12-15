import Proofs.QuicStreamAckedRISCV64Reset
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


def durable (i : Nat) := i + 8 ≤ 112 ∧ (i + 8 ≤ 80 ∨ 104 ≤ i)

theorem Saved.transport {m u : Bytes} {v : Address} (h : Saved p s v m)
    (keep : ∀ i, durable i → wordAt u (slot p i) = wordAt m (slot p i)) : Saved p s v u := by
  constructor
  · constructor
    · exact (keep 0 ⟨by decide,by decide⟩).trans h.saved1
    · exact (keep 8 ⟨by decide,by decide⟩).trans h.saved8
    · exact (keep 16 ⟨by decide,by decide⟩).trans h.saved9
    · exact (keep 24 ⟨by decide,by decide⟩).trans h.saved18
    · exact (keep 32 ⟨by decide,by decide⟩).trans h.saved19
    · exact (keep 40 ⟨by decide,by decide⟩).trans h.saved20
    · exact (keep 48 ⟨by decide,by decide⟩).trans h.saved21
    · exact (keep 56 ⟨by decide,by decide⟩).trans h.saved22
    · exact (keep 64 ⟨by decide,by decide⟩).trans h.saved23
    · exact (keep 72 ⟨by decide,by decide⟩).trans h.saved24
  · exact (keep 104 ⟨by decide,by decide⟩).trans h.offset

theorem Saved.stateWrite {m u : Bytes} {v : Address} (h : Saved p s v m)
    (g : Geometry .linuxRV p) (w : MemoryFrame p.ram.Contains m u) :
    Saved p s v u := by
  apply h.transport
  intro i fit
  exact w.stack g fit.1

theorem write_field (e : Loaded l a) (m : Bytes) (d : Nat) (fit : d + 8 ≤ 352)
    (v : Address) :
    let p := buffers a
    let u := written m (streamPtr a + BitVec.ofNat 64 d) v
    MemoryFrame p.ram.Contains m u ∧
      stateBytes u p =
        (Write.mk ((input a).stream+d) 8 v.toNat).apply (stateBytes m p) := by
  have space := stream_scope e d 8 fit (by decide)
  have bound : (input a).stream+d+8 ≤ (buffers a).extent := by have := slot_fit a; omega
  constructor
  · exact MemoryFrame.store m _ v space
  · dsimp only
    rw [streamAddr]
    have result := arenaStore e.geometry m bound v.isLt
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at result
    exact result

theorem header_after_flag (m : Bytes) (s : Nat) (v : Address) :
    readWord ((Write.mk (s+48) 8 v.toNat).apply m) (s+200) = readWord m (s+200) := by
  apply read_same
  intro i ge _
  unfold Write.apply
  dsimp only
  rw [if_neg (by omega)]

end Quic.StreamAcked.RISCV64
