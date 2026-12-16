import Proofs.QuicStreamAckedBelow
import Proofs.QuicStreamAckedX86MotionUse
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Saved.borrow {m u : Mem} {v : Address} (h : Saved p s v m)
    (g : Geometry os.profile p) (w : MemoryFrame (borrowed os.profile p) m u) :
    Saved p s v u := by
  apply h.transport
  intro i fit
  apply w.read64
  intro j hj
  have ok := g.keep_local (i := i) (by cases os <;> exact fit.1) hj
  rw [frame_base] at ok
  exact ok

end Quic.StreamAcked.X86_64
