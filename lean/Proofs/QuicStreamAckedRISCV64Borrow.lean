import Expected.QuicStreamAckedRISCV64Service
import Proofs.QuicStreamAckedMoveBinding
import Proofs.QuicStreamAckedMoveResult
import Proofs.QuicStreamAckedRISCV64Shift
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

theorem Moving.layout (h : Moving a b s r) (e : Loaded l a) (eng : Engines d (buffers a)) :
    moveArgs a eng b s = moveLayout (buffers a) .linuxRV b := by
  have base := bound_calls e d
  have heap := eng.heapEntry base b
  unfold moveLayout at heap
  dsimp only at heap
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have link : s.regs.get? .x1 = some (linkPC (buffers a) (advanceSite b)) := h.link
  have state : s.regs.get? .x10 = some (buffers a).state := h.stateArg
  have off : s.regs.get? .x11 = some ((buffers a).offsetPtr .linuxRV) := h.offsetArg
  have adjust : (buffers a).childSP .linuxRV = frame (buffers a) := BitVec.sub_zero _
  simp only [moveArgs,moveLayout,base.dest,heap,adjust,reg,state,off,sp,link]
  rfl

theorem Moving.transfer (h : Moving a b s r) (e : Loaded l a) (eng : Engines d (buffers a))
    (v : View (buffers a) (arena a s) (phase (bytes a a.initial) (buffers a)).1) :
    Transfer a.input (bytes a s) (moveArgs a eng b s) := by
  rw [h.layout e]
  refine ⟨rfl,rfl,?_,v⟩
  change readLE (bytes a s) ((buffers a).offsetPtr .linuxRV).toNat 8 = (input a).stream
  rw [← Quic.StreamAdvance.wordNat,h.saved.word e.geometry]
  unfold key input request requestAt
  dsimp only
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Moving.wrapper (h : Moving a b s r) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) (buffers a).entry (image .linuxRV) := by
  intro i hi
  have loc : ((buffers a).entry + BitVec.ofNat 64 i).toNat = (buffers a).entry.toNat + i :=
    offset_nat e.geometry.codeValid (d := i) hi (by decide : 0 < 1)
  have eq := wrapper_bytes e h.writes i hi
  rw [← loc] at eq
  unfold bytes mappedBytesView at eq
  rw [if_pos (BitVec.isLt _),BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact congrArg UInt8.toBitVec eq

end Quic.StreamAcked.RISCV64
