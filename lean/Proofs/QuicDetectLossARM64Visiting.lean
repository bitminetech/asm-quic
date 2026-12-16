import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SlotPtr
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

structure Visiting (a : Invocation os) (s : State) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  number : reg s 25 = largest a
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = (latestLossW a.input.x i)
  cursor : reg s 24 = (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) s.mem 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) s.mem 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) s.mem 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  record : reg s 0 = slotPtr (buffers a) item

def advanceTrace (p : Buffers) : List Event := [⟨p.entry+264,4,[]⟩]

theorem advance_run (e : Loaded l a)
    (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 264) (recPtr : reg s 0 = slotPtr (buffers a) item) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧ Visiting a t i item 268 := by
  let p := buffers a
  let t : State := {s with regs := s.regs.write 24 (reg s 24 + 1),pc := s.pc+4}
  have image := h.toControl.image e
  have path : Steps p.entry (advanceTrace p) s t :=
    scalarStep (s := s) ⟨66,by decide⟩ image h.running h.pc trivial (.stop t)
  have pct : t.pc = p.entry + 268 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 24 _).read j = _
    simp [RegFile.read,RegFile.write,n24]

  have idx : reg t 24 = BitVec.ofNat 64 (i+1) := by
    change reg s 24+1 = _
    rw [h.cursor,cursor_add]
  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    idx,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    recPtr⟩⟩

end Quic.DetectLoss.Machine.ARM64
