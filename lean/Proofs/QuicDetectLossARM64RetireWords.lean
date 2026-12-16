import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireOffsets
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

structure RetireWords (p : Buffers) (m : Memory) (c : Nat) (item : Expected.Slot) : Prop where
  connection : getWork p m 0 = BitVec.ofNat 64 c
  packet : getWork p m 8 = BitVec.ofNat 64 item.offset
  lost : getWork p m 16 = 0

def putRequest (p : Buffers) (m : Memory) (c : Nat) (item : Expected.Slot) :=
  let m0 := putWork p m 0 (BitVec.ofNat 64 c)
  let m1 := putWork p m0 8 (BitVec.ofNat 64 item.offset)
  putWork p m1 16 0

theorem request_effect (g : Geometry os.profile p) (m : Memory) (c : Nat) (item : Expected.Slot) :
    RetireWords p (putRequest p m c item) c item ∧
    ∀ j : Nat, j+8 ≤ 176 → (j+8 ≤ 96 ∨ 120 ≤ j) →
      (putRequest p m c item).read64 (slot p j) = m.read64 (slot p j) := by
  have other (m : Memory) (r w : Nat) (v : Address) (low : r+8 ≤ w) (hi : w+8 ≤ 32) :
      getWork p (putWork p m w v) r = getWork p m r :=
    work_keep g m w (96+r) hi (by omega) (by omega) v
  unfold putRequest
  dsimp only
  refine ⟨⟨?_,?_,work_written g _ _ (by decide) _⟩,?_⟩
  · rw [other _ 0 16 _ (by decide) (by decide),other _ 0 8 _ (by decide) (by decide),
      work_written g _ 0 (by decide)]
  · rw [other _ 8 16 _ (by decide) (by decide),work_written g _ 8 (by decide)]
  · intro j fit apart
    rw [work_keep g _ 16 j (by decide) fit (by omega),work_keep g _ 8 j (by decide) fit (by omega),
      work_keep g _ 0 j (by decide) fit (by omega)]

def requestTrace (p : Buffers) : List Event :=
  [⟨p.entry+516,4,[(.write,frame p+96,16)]⟩,⟨p.entry+520,4,[(.write,frame p+112,8)]⟩]

theorem request_run (e : Loaded l a)
    (h : RetireFrame a s i item 516) (c : reg s 9 = BitVec.ofNat 64 a.input.c) (r : reg s 0 = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (requestTrace (buffers a)) s t ∧
      RetireFrame a t i item 524 ∧ RetireWords (buffers a) t.mem a.input.c item := by
  let p := buffers a
  let vc := BitVec.ofNat 64 a.input.c
  let vr := BitVec.ofNat 64 item.offset
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have g := e.geometry
  let u : State := {s with mem := (s.mem.write64 (s.sp+96) (reg s 9)).write64 (s.sp+96+8) (reg s 0),pc := s.pc+4}
  let t : State := {u with mem := u.mem.write64 (u.sp+112) 0,pc := u.pc+4}
  have align : s.spAligned = true := by
    apply spAligned_of_mod
    rw [h.sp]
    have aligned := g.frame_align (initial_align e)
    rw [frame_base] at aligned;exact aligned
  have pair : Grant s 129 := by
    refine ⟨align,?_,?_⟩
    · change s.mem.canWrite (s.sp+96) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room g 96 8 (by decide) (by decide)))
    · change s.mem.canWrite (s.sp+96+8) 8 = true
      rw [h.sp,h.writes.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 104 8 (by decide) (by decide)))
  have mem0 : u.mem = putWork p (putWork p s.mem 0 vc) 8 vr := by
    change (s.mem.write64 (s.sp+96) (reg s 9)).write64 (s.sp+96+8) (reg s 0) = _
    rw [h.sp,c,r,BitVec.add_assoc];rfl
  have saved := (h.saved.workPut g 0 (by decide) vc).workPut g 8 (by decide) vr
  have stack := (work_frame g s.mem 0 (by decide) vc).trans (work_frame g _ 8 (by decide) vr)
  rw [← mem0] at saved stack
  have fixed : Fixed a u := ⟨h.fixed.1,h.fixed.2⟩
  have cu : Control a u := ⟨h.running,h.sp,fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have view : View p (arena a u) (arena a s) :=
    keep_state stack g.stateValid fun _ st hit => g.stateApart _ st (stack_in hit)
  have wr : Grant u 130 := by
    refine ⟨align,?_⟩
    change u.mem.canWrite (u.sp+112) 8 = true
    rw [cu.sp,cu.writes.writeable]
    exact e.writable _ _ (.inr (stack_room g 112 8 (by decide) (by decide)))
  have mem1 : t.mem = putWork p u.mem 16 0 := by
    change u.mem.write64 (u.sp+112) 0 = _
    rw [cu.sp];rfl
  have mem : t.mem = putRequest p s.mem a.input.c item := by rw [mem1,mem0];rfl
  have fixedT : Fixed a t := ⟨h.fixed.1,h.fixed.2⟩
  have done := cu.workStore (t := t) e view 16 (by decide) 0 mem1 h.running h.sp fixedT
  have pcu : u.pc = p.entry + 520 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 524 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨129,by decide⟩ (h.toControl.image e) h.running h.pc pair
    (scalarStep (s := u) ⟨130,by decide⟩ (cu.image e) h.running pcu wr (.stop t))
  obtain ⟨words,safe⟩ := request_effect g s.mem a.input.c item
  rw [← mem] at words safe
  refine ⟨t,?_,⟨done.1,pct,h.atSlot,h.progress.reframe done.2.1,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    (safe 144 (by decide) (by decide)).trans h.first,
    (safe 152 (by decide) (by decide)).trans h.last,
    (safe 160 (by decide) (by decide)).trans h.span,
    (safe 128 (by decide) (by decide)).trans h.history,
    (safe 136 (by decide) (by decide)).trans h.remaining⟩,words⟩
  simpa only [requestTrace,observe,h.sp,cu.sp] using path

end Quic.DetectLoss.Machine.ARM64
