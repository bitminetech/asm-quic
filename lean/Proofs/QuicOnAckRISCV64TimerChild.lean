import Proofs.QuicOnAckRISCV64TimerCode
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun
import Proofs.QuicSetLossTimerRFCRISCV64Baseline
noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_total : SetLossTimer.RFC9002.Registered.Total (SetLossTimer.RFC9002.RISCV64.registered .linux) := by
  exact SetLossTimer.RFC9002.RISCV64.linux_baseline_equal.terminationAndBounds

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : RAMMachine) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 390
  pc : t.regs.get? .PC = some (resume a.b .timer)
  status : t.regs.get? .x10 = some 0
  abi : SetLossTimer.RFC9002.RISCV64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.RISCV64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.RISCV64.registered .linux).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.RISCV64.registered .linux).scheduled (timerCall h e u) es

theorem TimerStart.checked_timer (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    {m : Bytes} (v : View (buffers a) (bytes a s) m)
    (grant : SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u)) :
    ∃ es t, TimerResult h e u m es t := by
  obtain ⟨t,es,w⟩ := timer_total (timerCall h e u) grant
  have raw := w.returns
  have fetched := w.retired
  have limit := w.limit
  have output := w.output
  let q := timerCall h e u
  have eb : q.load.base = a.b.child .timer := (u.base e.located e.link)
  have er : q.load.ret = resume a.b .timer := ((timer_target e u).2)
  change SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.RISCV64.advance q.load.base)
    (fun v => v.regs.get? .PC = some q.load.ret) s t at raw
  change SetLossTimer.RFC9002.RISCV64.LinkedFetched q.load.base s es t at fetched
  rw [er,eb] at raw
  rw [eb] at fetched
  change SetLossTimer.RFC9002.RISCV64.Output q t (SetLossTimer.RFC9002.reference (SetLossTimer.RFC9002.RISCV64.Invocation.cfg (timerCall h e u))).2 at output
  rw [h.config e u v] at output
  have steps : SetLossTimer.RFC9002.Registered.steps .linuxRV = 390 := by rfl
  refine ⟨es,t,⟨raw,fetched⟩,Nat.le_trans limit (Nat.le_of_eq steps),?_,w.status,w.abi,output,w.access,w.plan⟩
  exact raw.2


end Quic.OnAck.RISCV64
