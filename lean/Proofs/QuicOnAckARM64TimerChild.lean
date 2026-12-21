import Proofs.QuicOnAckARM64TimerData
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun
import Proofs.QuicSetLossTimerRFCARM64Baseline
namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_total (target : SetLossTimer.RFC9002.ARM64.OS) : SetLossTimer.RFC9002.Registered.Total (SetLossTimer.RFC9002.ARM64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.ARM64.linux_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.ARM64.windows_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.ARM64.macos_baseline_equal.terminationAndBounds

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : Arm64.State) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 365
  pc : t.pc = resume a.b .timer
  status : PTOPeriod.ARM64.ptr t 0 = 0
  abi : SetLossTimer.RFC9002.ARM64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.ARM64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).scheduled (timerCall h e u) es

theorem TimerStart.checked_timer (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    {m : Bytes} (v : View (buffers a) (bytes s.mem) m)
    (grant : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    ∃ es t, TimerResult h e u m es t := by
  obtain ⟨t,es,w⟩ := timer_total (timerOS os) (timerCall h e u) grant
  have raw := w.returns
  have fetched := w.retired
  have limit := w.limit
  have output := w.output
  let q := timerCall h e u
  have eb : q.load.base = a.b.child .timer := (timer_base u).trans (u.base e.located e.link)
  have er : q.load.ret = resume a.b .timer := (timer_ret u).trans ((timer_target e u).2)
  change SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance)
    (fun v => some v.pc = some q.load.ret) s t at raw
  change SetLossTimer.RFC9002.ARM64.LinkedFetched q.load.base s es t at fetched
  rw [er] at raw
  rw [eb] at fetched
  change SetLossTimer.RFC9002.ARM64.Output q t (SetLossTimer.RFC9002.reference (SetLossTimer.RFC9002.ARM64.Invocation.cfg (timerCall h e u))).2 at output
  rw [h.config e u v] at output
  have steps : SetLossTimer.RFC9002.Registered.steps (timerOS os).profile = 365 := by cases os <;> rfl
  refine ⟨es,t,⟨raw,fetched⟩,Nat.le_trans limit (Nat.le_of_eq steps),?_,Option.some.inj w.status,w.abi,output,w.access,w.plan⟩
  exact Option.some.inj raw.2


end Quic.OnAck.ARM64
