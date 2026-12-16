import Proofs.QuicStreamAckedRISCV64LocalPath
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : RAMMachine}

variable {b : Bool} {eng : Engines d (buffers a)}
variable {recov : Recovery d (buffers a) (lossOffset a)}

theorem MoveRun.raw (e : Loaded l a) {es : List Event}
    {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)}
    (run : MoveRun a eng b s i es t) : Path (stepAt a d) s t := by
  have bound := bound_calls e d
  have entry := run.entry.loaded
  have body : rawMove a b s t := by
    have path : StreamAdvance.RISCV64.FullSteps (moveArgs a eng b s).entry
        ((moveArgs a eng b s).rangesPC .linuxRV) (moveArgs a eng b s).heapEntry es s t :=
      run.run.2.1
    rw [run.layout] at path
    have ret : pcOf t = some (continuation (d.load (moveSite b))) :=
      run.run.2.2
    rw [bound.ret] at ret
    exact ⟨es,path,ret⟩
  refine Path.single ⟨some (moveSite b),⟨entry.pc,entry.returning⟩,?_⟩
  cases b <;> exact body

theorem LossRun.raw (e : Loaded l a) {es : List RetryEvent}
    {call : StreamLoss.RVBody.Call}
    (run : LossRun a recov s call es t) : Path (stepAt a d) s t := by
  have bound := bound_calls e d
  have pc : pcOf call.g.s = some call.g.d.b.entry := call.loaded.pc
  have link : linkOf call.g.s = some call.g.d.b.ret := call.loaded.link
  rw [run.entry,run.layout] at pc link
  have first : SetLossTimer.RFC9002.First (StreamLoss.RVBody.advance call.g.d.b)
      (fun u => pcOf u = some call.g.d.b.ret) call.g.s t := run.execution.first
  rw [run.entry,run.layout] at first
  refine Path.single ⟨some .retry,⟨?_,?_⟩,first⟩
  · rw [bound.dest];exact pc
  · rw [bound.ret];exact link

theorem Checked.raw (e : Loaded l a) {log : History} (h : Checked a z log t) :
    Path (stepAt a z.children) a.initial t := by
  cases h with
  | skipped path => exact path.raw e
  | plain _ path move tail => exact (path.raw e).append ((move.raw e).append (tail.raw e))
  | omitted _ _ path move mid loss tail =>
    exact (path.raw e).append ((move.raw e).append ((mid.raw e).append ((loss.raw e).append (tail.raw e))))

theorem Completed.run (h : Ready l a z) {log : History} (done : Completed a z log t) :
    rawReturn a z.children t := ⟨done.path.raw h.loaded,done.abi.pc⟩

theorem arbitrary (h : Ready l a z) (run : rawReturn a z.children t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total h
  cases raw_unique h run (done.run h)
  exact ⟨log,done⟩

end Quic.StreamAcked.RISCV64
