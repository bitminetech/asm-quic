import Expected.QuicConfirmRISCV64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicConfirmRISCV64Request
import Proofs.QuicConfirmGeometry

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)


theorem free_sp (p : Buffers) : p.childSP .linuxRV = frame p := by
  simp [Buffers.childSP,Put24.Contract.Profile.stack,Buffers.frameBase,ownSize,frame]

theorem free_align (e : Loaded l a) : ((buffers a).childSP .linuxRV).toNat % 16 = 0 :=
  e.geometry.child_align e.stackAligned

structure FreeStart (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) Site.tls)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) Site.tls)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)
  connPtr : HasWord s 9 (connection a)
  state : HasWord s 10 (buffers a).state
  source : HasWord s 11 ((buffers a).freeArg .linuxRV)

def freePayload (a : Invocation) (s : RAMMachine) : Nat :=
  readLE (bytes a s) ((buffers a).freeArg .linuxRV).toNat 8

theorem FreeStart.pointer (h : FreeStart a s) :
    reg s .x10 = (buffers a).state := by

  have ptr : s.regs.get? .x10 = some (buffers a).state := h.state
  unfold reg
  rw [ptr];rfl

def FreeStart.invocation (h : FreeStart a s)
    (heap : Heap (arena a s) (buffers a).extent) : HeapFree.RISCV64.Invocation :=
  ⟨s,(buffers a).extent,a.physical,a.footprint,
    Quic.StreamDropRx.viewHeap heap (by rw [h.pointer]; exact fun _ _ => rfl)⟩

theorem FreeStart.args (h : FreeStart a s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.RISCV64.buffers (d.load Site.tls).actualEntry (h.invocation heap) =
      freeBuffers (buffers a) d := by
  have ret := continuation_eq (bound_calls e d) Site.tls

  have src : s.regs.get? .x11 = some ((buffers a).freeArg .linuxRV) := h.source
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have ra : s.regs.get? .x1 = some (linkPC (buffers a) Site.tls) := h.link
  dsimp only [HeapFree.RISCV64.buffers,invocation,freeBuffers]
  rw [h.pointer,ret]
  unfold reg
  rw [src,sp,ra,← free_sp (buffers a)]
  rfl

theorem FreeStart.valid (h : FreeStart a s) (heap : Heap (arena a s) (buffers a).extent)
    (v : ValidPayload heap (freePayload a s)) (base : Address) :
    HeapFree.Registered.validOffset (bytes a s)
      (HeapFree.RISCV64.buffers base (h.invocation heap)) (h.invocation heap).heap := by
  have src : reg s .x11 = (buffers a).freeArg .linuxRV := by

    have g : s.regs.get? .x11 = some ((buffers a).freeArg .linuxRV) := h.source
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

end Quic.Confirm.Machine.RISCV64
