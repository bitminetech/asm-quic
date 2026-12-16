import Proofs.QuicDetectLossRISCV64Seeds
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
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def initTrace (p : Buffers) :=
  [event p 138,event p 140,event p 142 [(.write,frame p+160,8)],
    event p 144 [(.write,frame p+168,8)],event p 146 [(.write,frame p+176,8)]]

theorem init_run (e : Loaded l a) (h : WithCutoff a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a)) s t ∧ Initialized a t 148 := by
  let p := buffers a
  have pc : At (a := a) l s 138 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 24) e pc (by decide) (by decide) (by decide) 0 rfl 0 rfl
  let u := regStep l.actualEntry 138 s 24 0
  have cu : At (a := a) l u 140 := li.2
  have li2 := one_addi (src := 0) (dst := 22) e cu (by decide) (by decide) (by decide) 0 rfl 0 rfl
  let v := regStep l.actualEntry 140 u 22 0
  have cv : At (a := a) l v 142 := li2.2
  have first : HasWord u 24 0 := word_set (by decide) _
  have second : HasWord v 22 0 := word_set (by decide) _
  have spv : HasWord v 2 (frame p) := regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have g0 := (stackScope e 160 (by decide) (by decide)).2
  have wr0 := one_store8 (base := 2) (src := 0) e cv (by decide) (by decide) (by decide)
    (frame p) 0 (slot p 160) spv rfl 160 rfl rfl g0 g0.2.1
  let w := storeStep l.actualEntry 142 v (a.physical (slot p 160)) 8 ((0 : Address).setWidth 64)
  have cw : At (a := a) l w 144 := wr0.2
  have mem0 : bytes a w = putLocal p (bytes a v) 32 0 :=
    storeBytes (s := v) (v := slot p 160) e (stackFit e.geometry (d := 160) (by decide)).2.2 g0 142 0 rfl
  have spw : HasWord w 2 (frame p) := store_keeps (spv) (by decide) (by decide)
  have g1 := (stackScope e 168 (by decide) (by decide)).2
  have wr1 := one_store8 (base := 2) (src := 0) e cw (by decide) (by decide) (by decide)
    (frame p) 0 (slot p 168) spw rfl 168 rfl rfl g1 g1.2.1
  let y := storeStep l.actualEntry 144 w (a.physical (slot p 168)) 8 ((0 : Address).setWidth 64)
  have cy : At (a := a) l y 146 := wr1.2
  have mem1 : bytes a y = putLocal p (bytes a w) 40 0 :=
    storeBytes (s := w) (v := slot p 168) e (stackFit e.geometry (d := 168) (by decide)).2.2 g1 144 0 rfl
  have spy : HasWord y 2 (frame p) := store_keeps (spw) (by decide) (by decide)
  have g2 := (stackScope e 176 (by decide) (by decide)).2
  have wr2 := one_store8 (base := 2) (src := 0) e cy (by decide) (by decide) (by decide)
    (frame p) 0 (slot p 176) spy rfl 176 rfl rfl g2 g2.2.1
  let t := storeStep l.actualEntry 146 y (a.physical (slot p 176)) 8 ((0 : Address).setWidth 64)
  have ct : At (a := a) l t 148 := wr2.2
  have mem2 : bytes a t = putLocal p (bytes a y) 48 0 :=
    storeBytes (s := y) (v := slot p 176) e (stackFit e.geometry (d := 176) (by decide)).2.2 g2 146 0 rfl
  obtain ⟨saved,stack,seeds⟩ := seed_effect e h
  have mem : bytes a t = seedWords a (bytes a s) := by rw [mem2,mem1,mem0];rfl
  rw [← mem] at saved stack seeds
  have keep : View p (arena a t) (arena a s) := stack.state e.geometry
  have next : Control a t := ⟨store_keeps spy (by decide) (by decide),ct.frame,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  refine ⟨t,?_,⟨next,by rw [buffer_entry e];exact ct.pc,
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.storeStep.storeStep.storeStep,
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),keep.trans h.view,store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)⟩,
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (regStep_keeps (first) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (store_keeps (second) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide),seeds⟩
  have a1 : v.regs.get? .x2 = some (frame p) := spv
  have a2 : w.regs.get? .x2 = some (frame p) := spw
  have a3 : y.regs.get? .x2 = some (frame p) := spy
  unfold initTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,a1,a2,a3,Option.getD_some,List.cons_append,List.nil_append] using
    li.1.append (li2.1.append (wr0.1.append (wr1.1.append wr2.1)))

end Quic.DetectLoss.Machine.RISCV64
