import Proofs.QuicRecordGoneRISCV64Call
import Proofs.QuicRecordGoneIsolation

noncomputable section
namespace Quic.RecordGone.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def localWord (p : Buffers) (i : Nat) := slot p (112 + i)
def putLocal (p : Buffers) (m : Bytes) (i : Nat) (v : Address) := written m (localWord p i) v
def getLocal (p : Buffers) (m : Bytes) (i : Nat) := wordAt m (localWord p i)

theorem local_arg (p : Buffers) : p.arg .linuxRV = localWord p 0 := by
  rfl

variable {m : Bytes}

theorem Spills.put (h : Spills p s m) (g : Geometry .linuxRV p) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : Spills p s (putLocal p m i v) := by
  have keep (j : Nat) (hj : j+8 ≤ 112) :
      wordAt (putLocal p m i v) (slot p j) = wordAt m (slot p j) :=
    slotKeep g m (112 + i) j (by omega) (by omega) (by omega) v
  exact ⟨(keep 0 (by decide)).trans h.saved1,
    (keep 8 (by decide)).trans h.saved8,
    (keep 16 (by decide)).trans h.saved9,
    (keep 24 (by decide)).trans h.saved18,
    (keep 32 (by decide)).trans h.saved19,
    (keep 40 (by decide)).trans h.saved20,
    (keep 48 (by decide)).trans h.saved21,
    (keep 56 (by decide)).trans h.saved22,
    (keep 64 (by decide)).trans h.saved23,
    (keep 72 (by decide)).trans h.saved24,
    (keep 80 (by decide)).trans h.saved25,
    (keep 88 (by decide)).trans h.saved26,
    (keep 96 (by decide)).trans h.saved27⟩

theorem local_written (g : Geometry .linuxRV p) (m : Bytes) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getLocal p (putLocal p m i v) i = v :=
  wordWritten _ _ _

theorem local_keep (g : Geometry .linuxRV p) (m : Bytes) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 32) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    getLocal p (putLocal p m i v) j = getLocal p m j :=
  slotKeep g m (112 + i) (112 + j) (by omega) (by omega) (by omega) v

theorem local_frame (g : Geometry .linuxRV p) (m : Bytes) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite .linuxRV).Contains m (putLocal p m i v) :=
  MemoryFrame.store _ _ _ (stackFit g (d := 112 + i) (by omega)).1

theorem local_output (p : Buffers) : p.output .linuxRV = localWord p 8 := by
  rw [Buffers.output,local_arg]
  unfold localWord slot
  rw [BitVec.add_assoc];rfl

end Quic.RecordGone.RISCV64