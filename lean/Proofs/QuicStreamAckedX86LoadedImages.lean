import Proofs.QuicStreamAckedMoveImages
import Proofs.QuicStreamAckedX86Borrow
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

theorem Moving.bodyCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    readsImage s.mem.read (d.load (moveSite b)).actualEntry StreamAdvance.Registered.x86Image := by
  have code := (eng.body (bound_calls e d) b)
  intro i hi
  have fit : i < (StreamAdvance.Registered.fetchImage os.profile).length := by cases os <;> exact hi
  have outside : ¬ mutable os.profile (buffers a) ((d.load (moveSite b)).actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  rw [h.writes _ outside]
  exact env.body b i hi

theorem Moving.heapCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    HeapFree.X86_64.HasImage eng.heap.actualEntry s.mem := by
  have code := (eng.heapImage (bound_calls e d))
  intro i hi
  have fit : i < StreamAdvance.Registered.heapText os.profile := by cases os <;> exact hi
  have outside : ¬ mutable os.profile (buffers a) (eng.heap.actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  unfold HeapFree.X86_64.addr
  rw [h.writes _ outside]
  exact env.heap i hi

theorem Moving.removeCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    RangesRemove.X86_64.HasImage eng.remove.actualEntry s.mem := by
  have code := (eng.removeImage (bound_calls e d))
  intro i hi
  have fit : i < StreamAdvance.Registered.removeText os.profile := by cases os <;> exact hi
  have outside : ¬ mutable os.profile (buffers a) (eng.remove.actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  unfold RangesRemove.X86_64.addr
  rw [h.writes _ outside]
  exact env.remove i hi

end Quic.StreamAcked.X86_64
