import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SlotPtr
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

structure Visiting (a : Invocation) (s : RAMMachine) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  number : HasWord s 23 (largest a)
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 (latestLossW a.input.x i)
  cursor : HasWord s 22 (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  record : HasWord s 10 (slotPtr (buffers a) item)

def advanceTrace (p : Buffers) := [event p 226]

theorem advance_run (e : Loaded l a)
    (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 226) (recPtr : HasWord s 10 (slotPtr (buffers a) item)) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧ Visiting a t i item 228 := by
  let p := buffers a
  have pc : At (a := a) l s 226 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have add := one_addi (src := 22) (dst := 22) e pc (by decide) (by decide) (by decide)
    (BitVec.ofNat 64 i) h.cursor 1 rfl
  let t := regStep l.actualEntry 226 s 22 (BitVec.ofNat 64 i + 1)
  have ct : At (a := a) l t 228 := add.2
  have idx : HasWord t 22 (BitVec.ofNat 64 (i+1)) := by
    rw [← cursor_add];exact word_set (by decide) _
  refine ⟨t,?_,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,atSlot,h.progress,
    regStep_keeps (h.base) (by decide) (by decide) (by decide),
    regStep_keeps (h.index) (by decide) (by decide) (by decide),
    regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
    h.scratch.regStep,
    regStep_keeps (h.ptr) (by decide) (by decide) (by decide),
    regStep_keeps (h.number) (by decide) (by decide) (by decide),
    regStep_keeps (h.delay) (by decide) (by decide) (by decide),
    regStep_keeps (h.cutoff) (by decide) (by decide) (by decide),
    regStep_keeps (h.latest) (by decide) (by decide) (by decide),
    idx,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (recPtr) (by decide) (by decide) (by decide)⟩⟩
  unfold advanceTrace event
  rw [buffer_entry e]
  exact add.1

end Quic.DetectLoss.Machine.RISCV64
