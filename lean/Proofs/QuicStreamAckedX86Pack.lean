import Proofs.QuicStreamAckedX86Fin
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def pack (p : Buffers) (m : Mem) (r : Interval) (c : Address) :=
  let m1 := m.writeSize .q (slot p 0) r.start
  let m2 := m1.writeSize .q (slot p 8) r.stop
  let m3 := m2.writeSize .q (slot p 16) c
  m3

structure Packed (p : Buffers) (m : Mem) (r : Interval) (c : Address) : Prop where
  start : m.readSize .q (slot p 0) = r.start
  stop : m.readSize .q (slot p 8) = r.stop
  last : m.readSize .q (slot p 16) = c

theorem pack_spec (g : Geometry os.profile p) {m : Mem} {v : Address}
    (h : Saved p s v m) (r : Interval) (c : Address) :
    Packed p (pack p m r c) r c ∧ Saved p s v (pack p m r c) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (pack p m r c) := by
  let m1 := m.writeSize .q (slot p 0) r.start
  let m2 := m1.writeSize .q (slot p 8) r.stop
  refine ⟨⟨?_,?_,?_⟩,h.transport ?_,?_⟩
  · exact (stack_keep g m2 0 16 (by decide) (by decide) (by decide) c).trans
      ((stack_keep g m1 0 8 (by decide) (by decide) (by decide) r.stop).trans
      (stack_written g m 0 (by decide) r.start))
  · exact (stack_keep g m2 8 16 (by decide) (by decide) (by decide) c).trans
      (stack_written g m1 8 (by decide) r.stop)
  · exact stack_written g m2 16 (by decide) c
  · intro i dur
    obtain ⟨hi,apart⟩ := dur
    exact (stack_keep g m2 i 16 hi (by decide) (by omega) c).trans
      ((stack_keep g m1 i 8 hi (by decide) (by omega) r.stop).trans
      (stack_keep g m i 0 hi (by decide) (by omega) r.start))
  · exact (stack_word g 0 (by decide) m r.start).trans
      ((stack_word g 8 (by decide) m1 r.stop).trans
      (stack_word g 16 (by decide) m2 c))

end Quic.StreamAcked.X86_64
