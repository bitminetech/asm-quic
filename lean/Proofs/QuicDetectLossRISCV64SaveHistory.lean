import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64HistoryWords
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

structure ScanReady (a : Invocation) (s : RAMMachine) : Prop extends Initialized a s 196 where
  history : getLocal (buffers a) (bytes a s) 16 = historyPtr (buffers a) a.input.ring
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 a.input.x.history.length

def saveHistory (a : Invocation) (before : Bytes) :=
  let p := buffers a
  putLocal p (putLocal p before 16 (historyPtr p a.input.ring)) 24 (BitVec.ofNat 64 a.input.x.history.length)

theorem history_effect (e : Loaded l a) (h : HistoryWords a s) :
    Spills (buffers a) a.initial (saveHistory a (bytes a s)) ∧
    MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a s) (saveHistory a (bytes a s)) ∧
    Seeds a (saveHistory a (bytes a s)) ∧
    getLocal (buffers a) (saveHistory a (bytes a s)) 16 = historyPtr (buffers a) a.input.ring ∧
    getLocal (buffers a) (saveHistory a (bytes a s)) 24 = BitVec.ofNat 64 a.input.x.history.length := by
  have g := e.geometry
  dsimp only [saveHistory]
  refine ⟨(h.saved.put g 16 (by decide) _).put g 24 (by decide) _,
    (local_frame g _ 16 (by decide) _).trans (local_frame g _ 24 (by decide) _),⟨?_,?_,?_⟩,?_,?_⟩
  · rw [local_keep g _ 24 32 (by decide) (by decide) (by decide),
        local_keep g _ 16 32 (by decide) (by decide) (by decide)]
    exact h.seeds.first
  · rw [local_keep g _ 24 40 (by decide) (by decide) (by decide),
        local_keep g _ 16 40 (by decide) (by decide) (by decide)]
    exact h.seeds.last
  · rw [local_keep g _ 24 48 (by decide) (by decide) (by decide),
        local_keep g _ 16 48 (by decide) (by decide) (by decide)]
    exact h.seeds.span
  · rw [local_keep g _ 24 16 (by decide) (by decide) (by decide),local_written g _ 16 (by decide)]
  · rw [local_written g _ 24 (by decide)]

def saveTrace (p : Buffers) :=
  [event p 192 [(.write,frame p+144,8)],event p 194 [(.write,frame p+152,8)]]

theorem saveHistory_run (e : Loaded l a) (h : HistoryWords a s) :
    ∃ t, Steps (buffers a).entry (saveTrace (buffers a)) s t ∧ ScanReady a t := by
  let p := buffers a
  let b := historyPtr p a.input.ring
  let n := BitVec.ofNat 64 a.input.x.history.length
  have pc : At (a := a) l s 192 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have g0 := (stackScope e 144 (by decide) (by decide)).2
  have wr0 := one_store8 (base := 2) (src := 5) e pc (by decide) (by decide) (by decide)
    (frame p) b (slot p 144) h.sp h.history 144 rfl rfl g0 g0.2.1
  let u := storeStep l.actualEntry 192 s (a.physical (slot p 144)) 8 (b.setWidth 64)
  have cu : At (a := a) l u 194 := wr0.2
  have mem0 : bytes a u = putLocal p (bytes a s) 16 b :=
    storeBytes (s := s) (v := slot p 144) e (stackFit e.geometry (d := 144) (by decide)).2.2 g0 192 b rfl
  have spu : HasWord u 2 (frame p) := store_keeps h.sp (by decide) (by decide)
  have g1 := (stackScope e 152 (by decide) (by decide)).2
  have wr1 := one_store8 (base := 2) (src := 6) e cu (by decide) (by decide) (by decide)
    (frame p) n (slot p 152) spu (store_keeps h.count (by decide) (by decide)) 152 rfl rfl g1 g1.2.1
  let t := storeStep l.actualEntry 194 u (a.physical (slot p 152)) 8 (n.setWidth 64)
  have ct : At (a := a) l t 196 := wr1.2
  have mem1 : bytes a t = putLocal p (bytes a u) 24 n :=
    storeBytes (s := u) (v := slot p 152) e (stackFit e.geometry (d := 152) (by decide)).2.2 g1 194 n rfl
  obtain ⟨saved,stack,seeds,history,remaining⟩ := history_effect e h
  have mem : bytes a t = saveHistory a (bytes a s) := by rw [mem1,mem0];rfl
  rw [← mem] at saved stack seeds history remaining
  have keep : View p (arena a t) (arena a s) := stack.state e.geometry
  have next : Control a t := ⟨store_keeps spu (by decide) (by decide),ct.frame,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  refine ⟨t,?_,⟨⟨next,
    by rw [buffer_entry e];exact ct.pc,
    store_keeps (store_keeps (h.base) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.index) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.storeStep.storeStep,
    store_keeps (store_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide),keep.trans h.view,
    store_keeps (store_keeps (h.number) (by decide) (by decide)) (by decide) (by decide)⟩,
    store_keeps (store_keeps (h.delay) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.cutoff) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.latest) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.cursor) (by decide) (by decide)) (by decide) (by decide),seeds⟩,history,remaining⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  have y : u.regs.get? .x2 = some (frame p) := spu
  unfold saveTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append] using wr0.1.append wr1.1

end Quic.DetectLoss.Machine.RISCV64
