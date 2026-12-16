import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireOffsets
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

structure RetireWords (p : Buffers) (m : Mem) (c : Nat) (item : Expected.Slot) : Prop where
  connection : getWork p m 0 = BitVec.ofNat 64 c
  packet : getWork p m 8 = BitVec.ofNat 64 item.offset
  lost : getWork p m 16 = 0

def putRequest (p : Buffers) (m : Mem) (c : Nat) (item : Expected.Slot) :=
  let m0 := putWork p m 0 (BitVec.ofNat 64 c)
  let m1 := putWork p m0 8 (BitVec.ofNat 64 item.offset)
  putWork p m1 16 0

theorem request_effect (g : Geometry os.profile p) (m : Mem) (c : Nat) (item : Expected.Slot) :
    RetireWords p (putRequest p m c item) c item ∧
    ∀ j : Nat, j+8 ≤ 120 → (j+8 ≤ 32 ∨ 56 ≤ j) →
      (putRequest p m c item).readSize .q (slot p j) = m.readSize .q (slot p j) := by
  have other (m : Mem) (r w : Nat) (v : Address) (low : r+8 ≤ w) (hi : w+8 ≤ 32) :
      getWork p (putWork p m w v) r = getWork p m r :=
    work_keep g m w (32+r) hi (by omega) (by omega) v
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
  [⟨addr p.entry 599,5,[(.write,frame p+32,8)]⟩,⟨addr p.entry 604,5,[(.write,frame p+40,8)]⟩,
   ⟨addr p.entry 609,9,[(.write,frame p+48,8)]⟩]

theorem request_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : RetireFrame a s i item 599) (c : s.regs.rcx = BitVec.ofNat 64 a.input.c) (r : s.regs.rax = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (requestTrace (buffers a)) s t ∧
      RetireFrame a t i item 618 ∧ RetireWords (buffers a) t.mem a.input.c item := by
  let p := buffers a
  let vc := BitVec.ofNat 64 a.input.c
  let vr := BitVec.ofNat 64 item.offset
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have g := e.geometry
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rcx,rip := addr p.entry 604}
  have mem0 : u.mem = putWork p s.mem 0 vc := by
    change s.mem.writeSize .q (s.regs.rsp+32) s.regs.rcx = _
    rw [h.sp,c];rfl
  have one := Control.workStore (t := u) e h.toControl same 0 (by decide) vc mem0 h.running h.sp h.fixed
  let v : Cpu := {u with mem := u.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := addr p.entry 609}
  have mem1 : v.mem = putWork p u.mem 8 vr := by
    change u.mem.writeSize .q (s.regs.rsp+40) s.regs.rax = _
    rw [h.sp,r];rfl
  have two := Control.workStore (t := v) e one.1 one.2.1 8 (by decide) vr mem1 h.running h.sp h.fixed
  let t : Cpu := {v with mem := v.mem.writeSize .q (s.regs.rsp+48) 0,rip := addr p.entry 618}
  have mem2 : t.mem = putWork p v.mem 16 (0 : Address) := by
    change v.mem.writeSize .q (s.regs.rsp+48) 0 = _
    rw [h.sp];rfl
  have done := Control.workStore (t := t) e two.1 two.2.1 16 (by decide) (0 : Address) mem2 h.running h.sp h.fixed
  have mem : t.mem = putRequest p s.mem a.input.c item := by rw [mem2,mem1,mem0];rfl
  have path :=
    scalarStep (s := s) 599 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 599 ≠ 708) h))
      (scalarStep (s := u) 604 (by decide) (one.1.image e) rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 604 ≠ 708) h))
        (scalarStep (s := v) 609 (by decide) (two.1.image e) rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 609 ≠ 708) h)) (.stop t)))
  obtain ⟨words,safe⟩ := request_effect g s.mem a.input.c item
  rw [← mem] at words safe
  refine ⟨t,?_,⟨done.1,rfl,h.atSlot,h.progress.reframe done.2.1,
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
    (safe 64 (by decide) (by decide)).trans h.history,
    (safe 72 (by decide) (by decide)).trans h.remaining⟩,words⟩
  simpa only [requestTrace,observe,h.sp,one.1.sp,two.1.sp] using path

end Quic.DetectLoss.Machine.X86_64
