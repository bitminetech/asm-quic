import Proofs.QuicRecordGoneRISCV64Disclosure
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {z : Deployment l a} {i : Nat} {old : List Nat}

theorem round_run (r : Ready l a z) (cursor : Cursor a s i 160) (hi : i < (frames a).length)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (released : Released (buffers a).extent (arena a s) old) :
    ∃ log t retired, FrameRun a z s log t ∧ Cursor a t (i+1) 160 ∧
      Progress (buffers a).extent (arena a a.initial) (input a) (i+1) retired (arena a t) ∧
      Released (buffers a).extent (arena a t) retired ∧ Shown a i log ∧ log.count ≤ budget (buffers a) := by
  have e := r.loaded
  let p := buffers a
  obtain ⟨u,lead,start,view⟩ := handler_start e cursor hi r.ring prev
  have before := progress_transport prev (y := arena a u) view
  let f := (frames a)[i]
  have idx : (frames a)[i]? = some f := List.getElem?_eq_getElem hi
  have kind : f.acknowledged = (req a).acknowledged := (get_frame _ _ idx).2.2.2
  have small := handlerShort a
  have short : (advanceTrace (buffers a)).length ≤ 12 := by simp [advanceTrace]
  unfold frameSite at start
  cases mode : (req a).acknowledged
  · rw [if_neg (by simpa only [mode] using Bool.false_ne_true)] at start
    have flag := kind.trans mode
    obtain ⟨log,v,run,b,ctx,done⟩ := start.runLoss e r.loss z.handlers before idx flag
    have step := start.lossEffect e idx flag ctx done.result
    have effect := Progress.advance before idx step
    obtain ⟨t,tail,next,last⟩ := advance_run e (start.afterLoss e ctx done.abi) hi
    refine ⟨.loss (handlerTrace a) log (advanceTrace (buffers a)),t,old ++ [],.loss ⟨lead,handlerSafe e⟩ (start.location e) run
      ⟨tail,advanceTraceSafe e⟩,next,progress_transport effect last,?_,
      ⟨_,start.keyLoss e before idx flag ctx,.loss done.trace⟩,?_⟩
    · rw [loss_empty mode prev];exact Released.nil
    · have bound := done.limit
      rw [FrameLog.count,budget];omega
  · rw [if_pos mode] at start
    have flag := kind.trans mode
    obtain ⟨log,v,run,bound,b,ctx,done⟩ := start.runAck e r.ack z.handlers before idx flag
    obtain ⟨freed,step,kept⟩ := start.ackEffect e idx flag (released.move view) ctx done.result
    have effect := Progress.advance before idx step
    obtain ⟨w,jump,land,mid⟩ := resume_ack e (start.afterAck e ctx done.abi)
    obtain ⟨t,tail,next,last⟩ := advance_run e land hi
    refine ⟨.ack (handlerTrace a) log (resumeTrace (buffers a) ++ advanceTrace (buffers a)),t,old ++ freed,.ack ⟨lead,handlerSafe e⟩ (start.location e) run
      ⟨jump.append tail,joined (resumeTraceSafe e) (advanceTraceSafe e)⟩,next,
      progress_transport effect (last.trans mid),kept.move (last.trans mid),
      ⟨_,start.keyAck e before idx flag ctx,.ack done.trace⟩,?_⟩
    have back : (resumeTrace (buffers a)).length ≤ 2 := by simp [resumeTrace]
    rw [FrameLog.count,List.length_append,budget];omega

end Quic.RecordGone.RISCV64