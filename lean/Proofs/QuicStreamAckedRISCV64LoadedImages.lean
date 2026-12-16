import Proofs.QuicStreamAckedMoveImages
import Proofs.QuicStreamAckedRISCV64Borrow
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Moving.sameByte (h : Moving a b s r) (v : Address) (ok : ¬ mutable .linuxRV (buffers a) v) :
    mappedRead a.physical s v = mappedRead a.physical a.initial v := by
  have eq := h.writes v ok
  unfold bytes mappedBytesView at eq
  rw [if_pos v.isLt,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact congrArg UInt8.toBitVec eq

theorem Moving.bodyCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    readsImage (mappedRead a.physical s) (d.load (moveSite b)).actualEntry (StreamAdvance.Registered.fetchImage .linuxRV) := by
  have code := (eng.body (bound_calls e d) b)
  intro i hi
  have fit : i < (StreamAdvance.Registered.fetchImage .linuxRV).length := by exact hi
  have outside : ¬ mutable .linuxRV (buffers a) ((d.load (moveSite b)).actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  rw [h.sameByte _ outside]
  exact env.body b i hi

theorem Moving.heapCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    ∀ i < HeapFree.RISCV64.imageBytes.length,
      (mappedRead a.physical s) (eng.heap.actualEntry + BitVec.ofNat 64 i) = HeapFree.RISCV64.imageBytes[i]! := by
  have code := (eng.heapImage (bound_calls e d))
  intro i hi
  have fit : i < StreamAdvance.Registered.heapText .linuxRV := by exact hi
  have outside : ¬ mutable .linuxRV (buffers a) (eng.heap.actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  rw [h.sameByte _ outside]
  exact env.heap i hi

theorem Moving.removeCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    ∀ i < RangesRemove.RISCV64.imageBytes.length,
      (mappedRead a.physical s) (eng.remove.actualEntry + BitVec.ofNat 64 i) = RangesRemove.RISCV64.imageBytes[i]! := by
  have code := (eng.removeImage (bound_calls e d))
  intro i hi
  have fit : i < StreamAdvance.Registered.removeText .linuxRV := by exact hi
  have outside : ¬ mutable .linuxRV (buffers a) (eng.remove.actualEntry + BitVec.ofNat 64 i) :=
    text_at code i fit
  rw [h.sameByte _ outside]
  exact env.remove i hi

end Quic.StreamAcked.RISCV64
