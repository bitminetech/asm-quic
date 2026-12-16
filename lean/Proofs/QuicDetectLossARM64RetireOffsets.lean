import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SlotRun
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

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

structure RetireFrame (a : Invocation os) (s : State) (i : Nat) (item : Expected.Slot) (off : Nat) : Prop extends Control a s where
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
  latest : reg s 26 = (latestLossW a.input.x (i+1))
  cursor : reg s 24 = (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) s.mem 32 = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : getLocal (buffers a) s.mem 40 = (lastW (prefixCursor a.input.x (i+1)).2)
  span : getLocal (buffers a) s.mem 48 = (bestW (prefixCursor a.input.x (i+1)).2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

def offsetTrace (p : Buffers) : List Event := [⟨p.entry+508,4,[]⟩,⟨p.entry+512,4,[]⟩]

theorem offsets_run (e : Loaded l a)
    (h : Tracking a s i item 508 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a)) s t ∧
      RetireFrame a t i item 516 ∧ reg t 9 = BitVec.ofNat 64 a.input.c ∧
      reg t 0 = BitVec.ofNat 64 item.offset := by
  let p := buffers a
  have link : connection a - p.state = BitVec.ofNat 64 a.input.c := by
    change p.state + conn a - p.state = _
    have eq : (conn a).toNat = a.input.c := a.input.conn_nat
    rw [BitVec.add_comm,BitVec.add_sub_cancel,← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have slot : slotPtr p item - p.state = BitVec.ofNat 64 item.offset := by
    rw [slotPtr,BitVec.add_comm,BitVec.add_sub_cancel]
  let u := scalar s 127
  let t := scalar u 128
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 512 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 516 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 0 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n9]

  have path : Steps p.entry (offsetTrace p) s t :=
    scalarStep (s := s) ⟨127,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨128,by decide⟩ image h.running pcu trivial (.stop t))
  refine ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
  · change reg s 19 - reg s 27 = _
    rw [h.connPtr,h.base];exact link
  · change reg s 0 - reg s 27 = _
    rw [h.record,h.base];exact slot

end Quic.DetectLoss.Machine.ARM64
