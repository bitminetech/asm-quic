import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SlotPtr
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

structure Visiting (a : Invocation os) (s : Cpu) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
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
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x i)
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 (i+1))
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW (prefixCursor a.input.x i).2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW (prefixCursor a.input.x i).2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW (prefixCursor a.input.x i).2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  record : s.regs.rax = slotPtr (buffers a) item

def advanceTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 340,5,[(.read,frame p+8,8),(.write,frame p+8,8)]⟩]

theorem advance_run (e : Loaded l a) (targets : Targets (buffers a))
    (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 340) (recPtr : s.regs.rax = slotPtr (buffers a) item) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧ Visiting a t i item 345 := by
  let p := buffers a
  let v := s.mem.readSize .q (s.regs.rsp+8)
  let t : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+8) (v+1),flags := Flags.inc .q v s.flags,rip := addr p.entry 345}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 340 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 340 ≠ 708) h)) (.stop t)
  let val := BitVec.ofNat 64 (i+1)
  have inc : v+1 = val := by
    have orig : v = BitVec.ofNat 64 i := by unfold v;rw [h.sp];exact h.cursor
    rw [orig,cursor_add]
  have mem : t.mem = s.mem.writeSize .q (slot p 8) val := by
    change s.mem.writeSize .q (s.regs.rsp+8) (v+1) = _
    rw [h.sp,inc];rfl
  have stack := scratch_frame e.geometry s.mem 8 (by decide) val
  have saved := h.saved.stackPut e.geometry 8 (by decide) val
  have idx := scratch_written e.geometry s.mem 8 (by decide) val
  rw [← mem] at stack saved idx
  have view : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have keep (j : Nat) (fit : j+8 ≤ 120) (apart : 8+8 ≤ j ∨ j+8 ≤ 8) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem];exact scratch_keep e.geometry _ 8 j (by decide) fit apart val
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  refine ⟨t,?_,⟨ct,rfl,atSlot,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (keep 16 (by decide) (by decide)).trans h.number,
    h.delay,
    (keep 0 (by decide) (by decide)).trans h.cutoff,
    (keep 24 (by decide) (by decide)).trans h.latest,
    idx,
    (keep 80 (by decide) (by decide)).trans h.first,
    (keep 88 (by decide) (by decide)).trans h.last,
    (keep 96 (by decide) (by decide)).trans h.span,
    (keep 64 (by decide) (by decide)).trans h.history,
    (keep 72 (by decide) (by decide)).trans h.remaining,
    recPtr⟩⟩
  simpa only [advanceTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.X86_64
