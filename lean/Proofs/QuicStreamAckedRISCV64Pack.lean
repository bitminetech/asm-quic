import Proofs.QuicStreamAckedRISCV64Fin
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

def pack (p : Buffers) (m : Bytes) (r : Interval) (c : Address) :=
  let m1 := written m (slot p 80) r.start
  let m2 := written m1 (slot p 88) r.stop
  let m3 := written m2 (slot p 96) c
  m3

structure Packed (p : Buffers) (m : Bytes) (r : Interval) (c : Address) : Prop where
  start : wordAt m (slot p 80) = r.start
  stop : wordAt m (slot p 88) = r.stop
  last : wordAt m (slot p 96) = c

theorem pack_spec (g : Geometry .linuxRV p) {m : Bytes} {v : Address}
    (h : Saved p s v m) (r : Interval) (c : Address) :
    Packed p (pack p m r c) r c ∧ Saved p s v (pack p m r c) ∧
    MemoryFrame (p.stackWrite .linuxRV).Contains m (pack p m r c) := by
  let m1 := written m (slot p 80) r.start
  let m2 := written m1 (slot p 88) r.stop
  refine ⟨⟨?_,?_,?_⟩,h.transport ?_,?_⟩
  · exact (slotKeep g m2 96 80 (by decide) (by decide) (by decide) c).trans
      ((slotKeep g m1 88 80 (by decide) (by decide) (by decide) r.stop).trans
      (wordWritten m (slot p 80) r.start))
  · exact (slotKeep g m2 96 88 (by decide) (by decide) (by decide) c).trans
      (wordWritten m1 (slot p 88) r.stop)
  · exact wordWritten m2 (slot p 96) c
  · intro i dur
    obtain ⟨hi,apart⟩ := dur
    exact (slotKeep g m2 96 i (by decide) hi (by omega) c).trans
      ((slotKeep g m1 88 i (by decide) hi (by omega) r.stop).trans
      (slotKeep g m 80 i (by decide) hi (by omega) r.start))
  · exact (MemoryFrame.store m (slot p 80) r.start (stackFit g (d := 80) (by decide)).1).trans
      ((MemoryFrame.store m1 (slot p 88) r.stop (stackFit g (d := 88) (by decide)).1).trans
      (MemoryFrame.store m2 (slot p 96) c (stackFit g (d := 96) (by decide)).1))

end Quic.StreamAcked.RISCV64
