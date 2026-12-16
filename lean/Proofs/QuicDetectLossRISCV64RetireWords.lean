import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireOffsets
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

structure RetireWords (p : Buffers) (m : Bytes) (c : Nat) (item : Expected.Slot) : Prop where
  connection : getWork p m 0 = BitVec.ofNat 64 c
  packet : getWork p m 8 = BitVec.ofNat 64 item.offset
  lost : getWork p m 16 = 0

def putRequest (p : Buffers) (m : Bytes) (c : Nat) (item : Expected.Slot) :=
  let m0 := putWork p m 0 (BitVec.ofNat 64 c)
  let m1 := putWork p m0 8 (BitVec.ofNat 64 item.offset)
  putWork p m1 16 0

theorem request_effect (g : Geometry .linuxRV p) (m : Bytes) (c : Nat) (item : Expected.Slot) :
    RetireWords p (putRequest p m c item) c item ∧
    ∀ j : Nat, j+8 ≤ 192 → (j+8 ≤ 112 ∨ 136 ≤ j) →
      wordAt (putRequest p m c item) (slot p j) = wordAt m (slot p j) := by
  have other (m : Bytes) (r w : Nat) (v : Address) (low : r+8 ≤ w) (hi : w+8 ≤ 32) :
      getWork p (putWork p m w v) r = getWork p m r :=
    work_keep g m w (112+r) hi (by omega) (by omega) v
  unfold putRequest
  dsimp only
  refine ⟨⟨?_,?_,work_written g _ _ (by decide) _⟩,?_⟩
  · rw [other _ 0 16 _ (by decide) (by decide),other _ 0 8 _ (by decide) (by decide),
      work_written g _ 0 (by decide)]
  · rw [other _ 8 16 _ (by decide) (by decide),work_written g _ 8 (by decide)]
  · intro j fit apart
    rw [work_keep g _ 16 j (by decide) fit (by omega),work_keep g _ 8 j (by decide) fit (by omega),
      work_keep g _ 0 j (by decide) fit (by omega)]

def requestTrace (p : Buffers) :=
  [event p 432 [(.write,frame p+112,8)],event p 434 [(.write,frame p+120,8)],
    event p 436 [(.write,frame p+128,8)]]

theorem request_run (e : Loaded l a)
    (h : RetireFrame a s i item 432) (c : HasWord s 5 (BitVec.ofNat 64 a.input.c)) (r : HasWord s 10 (BitVec.ofNat 64 item.offset)) :
    ∃ t, Steps (buffers a).entry (requestTrace (buffers a)) s t ∧
      RetireFrame a t i item 438 ∧ RetireWords (buffers a) (bytes a t) a.input.c item := by
  let p := buffers a
  let vc := BitVec.ofNat 64 a.input.c
  let vr := BitVec.ofNat 64 item.offset
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have g := e.geometry
  have cs : At (a := a) l s 432 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have g0 := (stackScope e 112 (by decide) (by decide)).2
  have wr0 := one_store8 (base := 2) (src := 5) e cs (by decide) (by decide) (by decide)
    (frame p) vc (slot p 112) h.sp c 112 rfl rfl g0 g0.2.1
  let u := storeStep l.actualEntry 432 s (a.physical (slot p 112)) 8 (vc.setWidth 64)
  have cu : At (a := a) l u 434 := wr0.2
  have mem0 : bytes a u = putWork p (bytes a s) 0 vc :=
    storeBytes (s := s) (v := slot p 112) e (stackFit e.geometry (d := 112) (by decide)).2.2 g0 432 vc rfl
  have one := Control.workStore (t := u) e h.toControl same 0 (by decide) vc mem0
    (store_keeps h.sp (by decide) (by decide)) cu.frame
  have g1 := (stackScope e 120 (by decide) (by decide)).2
  have wr1 := one_store8 (base := 2) (src := 10) e cu (by decide) (by decide) (by decide)
    (frame p) vr (slot p 120) one.1.sp (store_keeps r (by decide) (by decide)) 120 rfl rfl g1 g1.2.1
  let v := storeStep l.actualEntry 434 u (a.physical (slot p 120)) 8 (vr.setWidth 64)
  have cv : At (a := a) l v 436 := wr1.2
  have mem1 : bytes a v = putWork p (bytes a u) 8 vr :=
    storeBytes (s := u) (v := slot p 120) e (stackFit e.geometry (d := 120) (by decide)).2.2 g1 434 vr rfl
  have two := Control.workStore (t := v) e one.1 one.2.1 8 (by decide) vr mem1
    (store_keeps one.1.sp (by decide) (by decide)) cv.frame
  have g2 := (stackScope e 128 (by decide) (by decide)).2
  have wr2 := one_store8 (base := 2) (src := 0) e cv (by decide) (by decide) (by decide)
    (frame p) (0 : Address) (slot p 128) two.1.sp rfl 128 rfl rfl g2 g2.2.1
  let t := storeStep l.actualEntry 436 v (a.physical (slot p 128)) 8 ((0 : Address).setWidth 64)
  have ct : At (a := a) l t 438 := wr2.2
  have mem2 : bytes a t = putWork p (bytes a v) 16 (0 : Address) :=
    storeBytes (s := v) (v := slot p 128) e (stackFit e.geometry (d := 128) (by decide)).2.2 g2 436 (0 : Address) rfl
  have done := Control.workStore (t := t) e two.1 two.2.1 16 (by decide) (0 : Address) mem2
    (store_keeps two.1.sp (by decide) (by decide)) ct.frame
  have mem : bytes a t = putRequest p (bytes a s) a.input.c item := by rw [mem2,mem1,mem0];rfl
  obtain ⟨words,safe⟩ := request_effect g (bytes a s) a.input.c item
  rw [← mem] at words safe
  refine ⟨t,?_,⟨done.1,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress.reframe done.2.1,
    store_keeps (store_keeps (store_keeps (h.base) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.index) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.storeStep.storeStep.storeStep,
    store_keeps (store_keeps (store_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.number) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.delay) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.cutoff) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.latest) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (h.cursor) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    (safe 160 (by decide) (by decide)).trans h.first,
    (safe 168 (by decide) (by decide)).trans h.last,
    (safe 176 (by decide) (by decide)).trans h.span,
    (safe 144 (by decide) (by decide)).trans h.history,
    (safe 152 (by decide) (by decide)).trans h.remaining⟩,words⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  have y : u.regs.get? .x2 = some (frame p) := one.1.sp
  have z : v.regs.get? .x2 = some (frame p) := two.1.sp
  simpa only [requestTrace,event,buffer_entry e,observe,reg,x,y,z,Option.getD_some,List.cons_append,List.nil_append]
    using wr0.1.append (wr1.1.append wr2.1)

end Quic.DetectLoss.Machine.RISCV64
