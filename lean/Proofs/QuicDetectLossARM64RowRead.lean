import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowTest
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

def rowReadTrace (p : Buffers) (b : Address) : List Event := [⟨p.entry+416,4,[(.read,b+8,8)]⟩]

theorem rowRead_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 416 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) s t ∧
      RowScan a t i item 420 q (row :: rows) bar ∧ reg t 13 = rowTime row := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+8) (rowOffset a.input.ring a.input.x (row :: rows)+8) :=
    a.input.rowField valid h.atSlot h.tail 8 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 8 (by decide)
  have val := ((prior_word (s := s) same e f).trans stable).trans
    (a.input.historyData valid h.atSlot h.tail).1
  let t := scalar s 104
  have image := h.toControl.image e
  have grant : Grant s 104 := by
    change s.mem.canRead (reg s 9+8) 8 = true
    rw [h.addr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have pct : t.pc = p.entry + 420 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n13 : j ≠ 13#5 := fun hj => (by decide : ¬18 ≤ (13#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 13 _).read j = _
    simp [RegFile.read,RegFile.write,n13]

  have path := scalarStep (s := s) ⟨104,by decide⟩ image h.running h.pc grant (.stop t)
  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
    h.remaining,
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    h.barrier⟩,?_⟩
  · simpa only [rowReadTrace,observe,h.addr] using path
  · change s.mem.read64 (reg s 9+8) = _
    rw [h.addr];exact val

end Quic.DetectLoss.Machine.ARM64
