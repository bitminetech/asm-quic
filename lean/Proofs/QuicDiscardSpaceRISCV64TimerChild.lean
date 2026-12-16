import Expected.QuicDiscardSpaceRISCV64TimerRun
import Proofs.QuicSetLossTimerRFCRISCV64Baseline
import Proofs.QuicDiscardSpaceRISCV64TimerAdmit
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem timer_total : SetLossTimer.RFC9002.Registered.Total (SetLossTimer.RFC9002.RISCV64.registered .linux) := by
  exact SetLossTimer.RFC9002.RISCV64.linux_baseline_equal.terminationAndBounds

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    (m : Bytes) (es : List TimerEvent) (t : RAMMachine) : Prop where
  run : TimerRun d s es t
  bound : es.length ≤ 390
  pc : t.regs.get? .PC = some (linkPC (buffers a) .timer)
  status : t.regs.get? .x10 = some 0
  abi : SetLossTimer.RFC9002.RISCV64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.RISCV64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timerInput m (connIndex (bytes a a.initial) (buffers a)))).2
  access : (SetLossTimer.RFC9002.RISCV64.registered .linux).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.RISCV64.registered .linux).scheduled (timerCall h e u) es

theorem TimerStart.checked_timer (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    {m : Bytes} (v : View (buffers a) (arena a s) m)
    (admit : SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u)) :
    ∃ es t, TimerResult h e u m es t := by
  obtain ⟨t,es,w⟩ := timer_total (timerCall h e u) admit
  have raw := w.returns
  have fetched := w.retired
  have limit := w.limit
  have output := w.output
  let q := timerCall h e u
  have eb : q.load.base = (d.load .timer).actualEntry := u.entry
  have er : q.load.ret = continuation (d.load .timer) := u.link
  change SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.RISCV64.advance q.load.base)
    (fun v => v.regs.get? .PC = some q.load.ret) s t at raw
  change SetLossTimer.RFC9002.RISCV64.LinkedFetched q.load.base s es t at fetched
  rw [er,eb] at raw
  rw [eb] at fetched
  change SetLossTimer.RFC9002.RISCV64.Output q t (SetLossTimer.RFC9002.reference (SetLossTimer.RFC9002.RISCV64.Invocation.cfg (timerCall h e u))).2 at output
  rw [h.config e u v] at output
  have steps : SetLossTimer.RFC9002.Registered.steps .linuxRV = 390 := by rfl
  refine ⟨es,t,⟨raw,fetched⟩,Nat.le_trans limit (Nat.le_of_eq steps),?_,w.status,w.abi,output,w.access,w.plan⟩
  exact raw.2.trans (congrArg some (continuation_eq (bound_calls e d) _))

end Quic.DiscardSpace.Machine.RISCV64
