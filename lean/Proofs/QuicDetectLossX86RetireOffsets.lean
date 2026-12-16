import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SlotRun
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

structure RetireFrame (a : Invocation os) (s : Cpu) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x (i+1))
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 (i+1))
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW (prefixCursor a.input.x (i+1)).2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW (prefixCursor a.input.x (i+1)).2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

open Quic.HeapFree.X86_64 (cmp)

def offsetTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 590,3,[]⟩,⟨addr p.entry 593,3,[]⟩,⟨addr p.entry 596,3,[]⟩]

theorem offsets_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : Tracking a s i item 590 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a)) s t ∧
      RetireFrame a t i item 599 ∧ t.regs.rcx = BitVec.ofNat 64 a.input.c ∧
      t.regs.rax = BitVec.ofNat 64 item.offset := by
  let p := buffers a
  have link : connection a - p.state = BitVec.ofNat 64 a.input.c := by
    change p.state + conn a - p.state = _
    have eq : (conn a).toNat = a.input.c := a.input.conn_nat
    rw [BitVec.add_comm,BitVec.add_sub_cancel,← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have slot : slotPtr p item - p.state = BitVec.ofNat 64 item.offset := by
    rw [slotPtr,BitVec.add_comm,BitVec.add_sub_cancel]
  let u : Cpu := {s with regs := {s.regs with rcx := s.regs.rbx},rip := addr p.entry 593}
  let v : Cpu := {cmp u .q u.regs.rcx u.regs.r15 with
    regs := {u.regs with rcx := u.regs.rcx - u.regs.r15},rip := addr p.entry 596}
  let t : Cpu := {cmp v .q v.regs.rax v.regs.r15 with
    regs := {v.regs with rax := v.regs.rax - v.regs.r15},rip := addr p.entry 599}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (offsetTrace p) s t :=
    scalarStep (s := s) 590 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 590 ≠ 708) h))
      (scalarStep (s := u) 593 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 593 ≠ 708) h))
        (scalarStep (s := v) 596 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 596 ≠ 708) h)) (.stop t)))
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining⟩,?_,?_⟩
  · change s.regs.rbx - s.regs.r15 = _
    rw [h.connPtr,h.base];exact link
  · change s.regs.rax - s.regs.r15 = _
    rw [h.record,h.base];exact slot

end Quic.DetectLoss.Machine.X86_64
