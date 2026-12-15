import Proofs.QuicStreamAckedARM64Fin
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

def pack (p : Buffers) (m : Memory) (r : Interval) (c : Address) :=
  let m1 := m.write64 (slot p 64) r.start
  let m2 := m1.write64 (slot p 72) r.stop
  let m3 := m2.write64 (slot p 80) c
  m3

structure Packed (p : Buffers) (m : Memory) (r : Interval) (c : Address) : Prop where
  start : m.read64 (slot p 64) = r.start
  stop : m.read64 (slot p 72) = r.stop
  last : m.read64 (slot p 80) = c

theorem pack_spec (g : Geometry os.profile p) {m : Memory} {v : Address}
    (h : Saved p s v m) (r : Interval) (c : Address) :
    Packed p (pack p m r c) r c ∧ Saved p s v (pack p m r c) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (pack p m r c) := by
  let m1 := m.write64 (slot p 64) r.start
  let m2 := m1.write64 (slot p 72) r.stop
  refine ⟨⟨?_,?_,?_⟩,h.transport ?_,?_⟩
  · exact (stack_keep g m2 64 80 (by decide) (by decide) (by decide) c).trans
      ((stack_keep g m1 64 72 (by decide) (by decide) (by decide) r.stop).trans
      (stack_written g m 64 (by decide) r.start))
  · exact (stack_keep g m2 72 80 (by decide) (by decide) (by decide) c).trans
      (stack_written g m1 72 (by decide) r.stop)
  · exact stack_written g m2 80 (by decide) c
  · intro i dur
    obtain ⟨hi,apart⟩ := dur
    exact (stack_keep g m2 i 80 hi (by decide) (by omega) c).trans
      ((stack_keep g m1 i 72 hi (by decide) (by omega) r.stop).trans
      (stack_keep g m i 64 hi (by decide) (by omega) r.start))
  · exact (stack_word g 64 (by decide) m r.start).trans
      ((stack_word g 72 (by decide) m1 r.stop).trans
      (stack_word g 80 (by decide) m2 c))

end Quic.StreamAcked.ARM64
