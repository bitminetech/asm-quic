import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ChooseStart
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

def saveEndpointsTrace (p : Buffers) :=
  [event p 408 [(.write,frame p+160,8)],event p 410 [(.write,frame p+168,8)]]

theorem saveEndpoints_run (e : Loaded l a) (h : Tracking a s i item 408 q)
    {st : SpanSweep} (first : HasWord s 5 (earliestW (some st))) (time : HasWord s 7 (lastW (some st)))
    (prior : bestW (some st) = bestW q.2) :
    ∃ t, Steps (buffers a).entry (saveEndpointsTrace (buffers a)) s t ∧
      Tracking a t i item 412 (q.1,some st) ∧ HasWord t 7 (lastW (some st)) ∧
      HasWord t 5 (earliestW (some st)) := by
  let p := buffers a
  let b := earliestW (some st)
  let n := lastW (some st)
  have pc : At (a := a) l s 408 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have g0 := (stackScope e 160 (by decide) (by decide)).2
  have wr0 := one_store8 (base := 2) (src := 5) e pc (by decide) (by decide) (by decide)
    (frame p) b (slot p 160) h.sp first 160 rfl rfl g0 g0.2.1
  let u := storeStep l.actualEntry 408 s (a.physical (slot p 160)) 8 (b.setWidth 64)
  have cu : At (a := a) l u 410 := wr0.2
  have mem0 : bytes a u = putLocal p (bytes a s) 32 b :=
    storeBytes (s := s) (v := slot p 160) e (stackFit e.geometry (d := 160) (by decide)).2.2 g0 408 b rfl
  have spu : HasWord u 2 (frame p) := store_keeps h.sp (by decide) (by decide)
  have g1 := (stackScope e 168 (by decide) (by decide)).2
  have wr1 := one_store8 (base := 2) (src := 7) e cu (by decide) (by decide) (by decide)
    (frame p) n (slot p 168) spu (store_keeps time (by decide) (by decide)) 168 rfl rfl g1 g1.2.1
  let t := storeStep l.actualEntry 410 u (a.physical (slot p 168)) 8 (n.setWidth 64)
  have ct : At (a := a) l t 412 := wr1.2
  have mem1 : bytes a t = putLocal p (bytes a u) 40 n :=
    storeBytes (s := u) (v := slot p 168) e (stackFit e.geometry (d := 168) (by decide)).2.2 g1 410 n rfl
  have mem : bytes a t = putLocal p (putLocal p (bytes a s) 32 b) 40 n := by rw [mem1,mem0]
  have g := e.geometry
  have saved := (h.saved.put g 32 (by decide) b).put g 40 (by decide) n
  have stack := (local_frame g (bytes a s) 32 (by decide) b).trans (local_frame g _ 40 (by decide) n)
  rw [← mem] at saved stack
  have keep : View p (arena a t) (arena a s) := stack.state e.geometry
  have next : Control a t := ⟨store_keeps spu (by decide) (by decide),ct.frame,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 64) (apart : j+8 ≤ 32 ∨ 40+8 ≤ j) :
      getLocal p (bytes a t) j = getLocal p (bytes a s) j := by
    rw [mem,local_keep g _ 40 j (by decide) fit (by omega)]
    exact local_keep g _ 32 j (by decide) fit (by omega) _
  have low : getLocal p (bytes a t) 32 = b := by
    rw [mem,local_keep g _ 40 32 (by decide) (by decide) (by decide),local_written g _ 32 (by decide)]
  have high : getLocal p (bytes a t) 40 = n := by rw [mem,local_written g _ 40 (by decide)]
  refine ⟨t,?_,⟨next,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress.reframe keep,
    store_keeps (store_keeps (h.base) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.index) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.storeStep.storeStep,
    store_keeps (store_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.number) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.delay) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.cutoff) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.latest) (by decide) (by decide)) (by decide) (by decide),
    store_keeps (store_keeps (h.cursor) (by decide) (by decide)) (by decide) (by decide),
    low,
    high,
    by change _ = bestW (some st);rw [prior];exact (safe 48 (by decide) (by decide)).trans h.span,
    (safe 16 (by decide) (by decide)).trans h.history,
    (safe 24 (by decide) (by decide)).trans h.remaining,
    store_keeps (store_keeps (h.record) (by decide) (by decide)) (by decide) (by decide)⟩,
    store_keeps (store_keeps (time) (by decide) (by decide)) (by decide) (by decide),store_keeps (store_keeps (first) (by decide) (by decide)) (by decide) (by decide)⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  have y : u.regs.get? .x2 = some (frame p) := spu
  unfold saveEndpointsTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append] using wr0.1.append wr1.1

end Quic.DetectLoss.Machine.RISCV64
