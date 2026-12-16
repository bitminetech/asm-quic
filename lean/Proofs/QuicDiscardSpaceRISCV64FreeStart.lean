import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64RecordDone
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

structure FreeStart (a : Invocation) (k : BufferKind) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) k.site)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) k.site)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)
  base : HasWord s 25 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (pn a)
  timerRegs : TimerRegs s
  state : HasWord s 10 (buffers a).state
  source : HasWord s 11 ((buffers a).arg .linuxRV)

def freePayload (a : Invocation) (s : RAMMachine) : Nat :=
  readLE (bytes a s) ((buffers a).arg .linuxRV).toNat 8

theorem FreeStart.pointer (h : FreeStart a k s) :
    reg s .x10 = (buffers a).state := by

  have ptr : s.regs.get? .x10 = some (buffers a).state := h.state
  unfold reg
  rw [ptr];rfl

def FreeStart.invocation (h : FreeStart a k s)
    (heap : Heap (arena a s) (buffers a).extent) : HeapFree.RISCV64.Invocation :=
  ⟨s,(buffers a).extent,a.physical,a.footprint,
    Quic.StreamDropRx.viewHeap heap (by rw [h.pointer]; exact fun _ _ => rfl)⟩

theorem FreeStart.args (h : FreeStart a k s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap) =
      freeBuffers (buffers a) d k := by
  have ret := continuation_eq (bound_calls e d) k.site

  have src : s.regs.get? .x11 = some ((buffers a).arg .linuxRV) := h.source
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have ra : s.regs.get? .x1 = some (linkPC (buffers a) k.site) := h.link
  dsimp only [HeapFree.RISCV64.buffers,invocation,freeBuffers]
  rw [h.pointer,ret]
  unfold reg
  rw [src,sp,ra,← guest_sp a d s]
  rfl

theorem FreeStart.valid (h : FreeStart a k s) (heap : Heap (arena a s) (buffers a).extent)
    (v : ValidPayload heap (freePayload a s)) (base : Address) :
    HeapFree.Registered.validOffset (bytes a s)
      (HeapFree.RISCV64.buffers base (h.invocation heap)) (h.invocation heap).heap := by
  have src : reg s .x11 = (buffers a).arg .linuxRV := by

    have g : s.regs.get? .x11 = some ((buffers a).arg .linuxRV) := h.source
    unfold reg
    rw [g];rfl

  unfold HeapFree.Registered.validOffset
  have off : HeapFree.Registered.offsetWord (bytes a s)
      (HeapFree.RISCV64.buffers base (h.invocation heap)) = freePayload a s := by
    change readLE (bytes a s) (reg s .x11).toNat 8 = _
    rw [src];rfl
  rw [off]
  rcases v with nil | ⟨b,pick⟩
  · exact .inl nil
  · refine .inr ⟨b,?_⟩
    exact pick

end Quic.DiscardSpace.Machine.RISCV64
