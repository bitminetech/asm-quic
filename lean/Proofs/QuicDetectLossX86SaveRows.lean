import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowSweep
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

def saveRowsTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 527,5,[(.write,frame p+64,8)]⟩,⟨addr p.entry 532,5,[(.write,frame p+72,8)]⟩]

theorem saveRows_run (e : Loaded l a) (targets : Targets (buffers a)) (h : RowScan a s i item 527 q rows bar) :
    ∃ t, Steps (buffers a).entry (saveRowsTrace (buffers a)) s t ∧
      Tracking a t i item 537 (rows,q.2) ∧ t.regs.r8 = packetTimeW a.input item ∧ t.regs.rdx = bar := by
  let p := buffers a
  let b := rowPtr p a.input.ring a.input.x rows
  let n := BitVec.ofNat 64 rows.length
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.r9,rip := addr p.entry 532}
  let t : Cpu := {u with mem := u.mem.writeSize .q (s.regs.rsp+72) s.regs.r10,rip := addr p.entry 537}
  have image := h.toControl.image e
  have code := canonical_code e
  have mem0 : u.mem = putLocal p s.mem 16 b := by
    change s.mem.writeSize .q (s.regs.rsp+64) s.regs.r9 = _
    rw [h.sp,h.addr];rfl
  have st := local_frame e.geometry s.mem 16 (by decide) b
  have sp := h.saved.put e.geometry 16 (by decide) b
  rw [← mem0] at st sp
  have imageU := Control.image (s := u) ⟨h.running,h.sp,h.fixed,sp,h.writes.trans (st.weaken fun _ => Or.inr)⟩ e
  have path :=
    scalarStep (s := s) 527 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 527 ≠ 708) h))
      (scalarStep (s := u) 532 (by decide) imageU rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 532 ≠ 708) h)) (.stop t))
  have mem : t.mem = putLocal p (putLocal p s.mem 16 b) 24 n := by
    change u.mem.writeSize .q (s.regs.rsp+72) s.regs.r10 = _
    rw [h.sp,h.count,mem0];rfl
  have g := e.geometry
  have saved := (h.saved.put g 16 (by decide) b).put g 24 (by decide) n
  have stack := (local_frame g s.mem 16 (by decide) b).trans (local_frame g _ 24 (by decide) n)
  rw [← mem] at saved stack
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 120) (apart : j+8 ≤ 64 ∨ 72+8 ≤ j) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem]
    unfold putLocal localWord slot
    rw [stack_keep g _ j (48+24) (by omega) (by decide) (by omega)]
    exact stack_keep g _ j (48+16) (by omega) (by decide) (by omega) _
  have low : getLocal p t.mem 16 = b := by
    rw [mem,local_keep g _ 24 16 (by decide) (by decide) (by decide),local_written g _ 16 (by decide)]
  have high : getLocal p t.mem 24 = n := by rw [mem,local_written g _ 24 (by decide)]
  refine ⟨t,?_,⟨next,rfl,h.atSlot,h.progress.reframe keep,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (safe 16 (by decide) (by decide)).trans h.number,
    h.delay,
    (safe 0 (by decide) (by decide)).trans h.cutoff,
    (safe 24 (by decide) (by decide)).trans h.latest,
    (safe 8 (by decide) (by decide)).trans h.cursor,
    (safe 80 (by decide) (by decide)).trans h.first,
    (safe 88 (by decide) (by decide)).trans h.last,
    (safe 96 (by decide) (by decide)).trans h.span,
    low,
    high,
    h.record⟩,
    h.time,h.barrier⟩
  simpa only [saveRowsTrace,observe,h.sp,show u.regs.rsp = frame p from h.sp] using path

end Quic.DetectLoss.Machine.X86_64
