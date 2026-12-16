import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SaveEndpoints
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

def writeBestTrace (p : Buffers) := [event p 422 [(.write,frame p+176,8)]]

theorem writeBest_run (e : Loaded l a) {st result : SpanSweep}
    (h : Tracking a s i item 422 (rows,some st))
    (lo : result.earliest = st.earliest) (hi : result.last = st.last)
    (value : HasWord s 7 (bestW (some result))) :
    ∃ t, Steps (buffers a).entry (writeBestTrace (buffers a)) s t ∧
      Tracking a t i item 424 (rows,some result) := by
  let p := buffers a
  let val := bestW (some result)
  have pc : At (a := a) l s 422 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant := (stackScope e 176 (by decide) (by decide)).2
  have save := one_store8 (base := 2) (src := 7) e pc (by decide) (by decide) (by decide)
    (frame p) val (slot p 176) h.sp value 176 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 422 s (a.physical (slot p 176)) 8 (val.setWidth 64)
  have mem : bytes a t = putLocal p (bytes a s) 48 val :=
    storeBytes (s := s) (v := slot p 176) e (stackFit e.geometry (d := 176) (by decide)).2.2 grant 422 val rfl
  have g := e.geometry
  have saved := h.saved.put g 48 (by decide) val
  have stack := local_frame g (bytes a s) 48 (by decide) val
  have best := local_written g (bytes a s) 48 (by decide) val
  rw [← mem] at saved stack best
  have keep : View p (arena a t) (arena a s) := stack.state e.geometry
  have next : Control a t := ⟨store_keeps h.sp (by decide) (by decide),save.2.frame,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 48) :
      getLocal p (bytes a t) j = getLocal p (bytes a s) j := by
    rw [mem];exact local_keep g _ 48 j (by decide) (by omega) (by omega) _
  have firstEq : earliestW (some result) = earliestW (some st) :=
    congrArg (BitVec.ofNat 64) lo
  have lastEq : lastW (some result) = lastW (some st) :=
    congrArg (BitVec.ofNat 64) hi
  refine ⟨t,?_,⟨next,by rw [buffer_entry e];exact save.2.pc,h.atSlot,h.progress.reframe keep,
    store_keeps (h.base) (by decide) (by decide),
    store_keeps (h.index) (by decide) (by decide),
    store_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.storeStep,
    store_keeps (h.ptr) (by decide) (by decide),
    store_keeps (h.number) (by decide) (by decide),
    store_keeps (h.delay) (by decide) (by decide),
    store_keeps (h.cutoff) (by decide) (by decide),
    store_keeps (h.latest) (by decide) (by decide),
    store_keeps (h.cursor) (by decide) (by decide),
    ((safe 32 (by decide)).trans h.first).trans firstEq.symm,
    ((safe 40 (by decide)).trans h.last).trans lastEq.symm,
    best,
    (safe 16 (by decide)).trans h.history,
    (safe 24 (by decide)).trans h.remaining,
    store_keeps (h.record) (by decide) (by decide)⟩⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  simpa only [writeBestTrace,event,buffer_entry e,observe,reg,x,Option.getD_some] using save.1

end Quic.DetectLoss.Machine.RISCV64
