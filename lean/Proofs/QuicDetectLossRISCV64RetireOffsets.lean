import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SlotRun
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

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

structure RetireFrame (a : Invocation) (s : RAMMachine) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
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
  latest : HasWord s 24 (latestLossW a.input.x (i+1))
  cursor : HasWord s 22 (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW (prefixCursor a.input.x (i+1)).2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW (prefixCursor a.input.x (i+1)).2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

def offsetTrace (p : Buffers) := [event p 424,event p 428]

theorem offsets_run (e : Loaded l a)
    (h : Tracking a s i item 424 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a)) s t ∧
      RetireFrame a t i item 432 ∧ HasWord t 5 (BitVec.ofNat 64 a.input.c) ∧
      HasWord t 10 (BitVec.ofNat 64 item.offset) := by
  let p := buffers a
  have link : connection a - p.state = BitVec.ofNat 64 a.input.c := by
    change p.state + conn a - p.state = _
    have eq : (conn a).toNat = a.input.c := a.input.conn_nat
    rw [BitVec.add_comm,BitVec.add_sub_cancel,← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have slot : slotPtr p item - p.state = BitVec.ofNat 64 item.offset := by
    rw [slotPtr,BitVec.add_comm,BitVec.add_sub_cancel]
  have pc : At (a := a) l s 424 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have offC := one_sub (lhs := 9) (rhs := 25) (dst := 5) e pc (by decide) (by decide) (by decide)
    (by decide) (connection a) p.state h.connPtr h.base rfl
  dsimp only at offC
  rw [link] at offC
  let u := regStep l.actualEntry 424 s 5 (BitVec.ofNat 64 a.input.c)
  have cu : At (a := a) l u 428 := offC.2
  have offR := one_sub (lhs := 10) (rhs := 25) (dst := 10) e cu (by decide) (by decide) (by decide)
    (by decide) (slotPtr p item) p.state
    (regStep_keeps h.record (by decide) (by decide) (by decide))
    (regStep_keeps h.base (by decide) (by decide) (by decide)) rfl
  dsimp only at offR
  rw [slot] at offR
  have idx : HasWord u 5 (BitVec.ofNat 64 a.input.c) := word_set (by decide) _
  unfold offsetTrace event
  rw [buffer_entry e]
  exact ⟨_,offC.1.append offR.1,⟨⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),offR.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact offR.2.pc,h.atSlot,h.progress,
    regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep,
    regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩,
    regStep_keeps idx (by decide) (by decide) (by decide),word_set (by decide) _⟩

end Quic.DetectLoss.Machine.RISCV64
