import Proofs.QuicOnAckX86TimerDispatch
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun
import Proofs.QuicSetLossTimerRFCX86_64Baseline
namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_total (target : SetLossTimer.RFC9002.X86_64.OS) : SetLossTimer.RFC9002.Registered.Total (SetLossTimer.RFC9002.X86_64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.X86_64.linux_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.X86_64.windows_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.X86_64.macos_baseline_equal.terminationAndBounds

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : Cpu) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 370
  pc : t.rip = resume a.b .timer
  status : t.regs.rax = 0
  abi : SetLossTimer.RFC9002.X86_64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.X86_64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.X86_64.registered (timerOS os)).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.X86_64.registered (timerOS os)).scheduled (timerCall h e u) es

theorem TimerStart.checked_timer (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    {m : Bytes} (v : View (buffers a) (bytes s.mem) m)
    (grant : SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u)) :
    ∃ es t, TimerResult h e u m es t := by
  obtain ⟨t,es,w⟩ := timer_total (timerOS os) (timerCall h e u) grant
  have raw := w.returns
  have fetched := w.retired
  have limit := w.limit
  have output := w.output
  let q := timerCall h e u
  have eb : q.load.base = a.b.child .timer := (timer_base u).trans (u.base e.located e.link)
  have er : q.load.ret = resume a.b .timer := (timer_ret u).trans ((timer_target e u).2)
  change SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.X86_64.advance q.load.base)
    (fun v => some v.rip = some q.load.ret) s t at raw
  change SetLossTimer.RFC9002.X86_64.AllFetched q.load.base s es t at fetched
  rw [er,eb] at raw
  rw [eb] at fetched
  change SetLossTimer.RFC9002.X86_64.Output q t (SetLossTimer.RFC9002.reference (SetLossTimer.RFC9002.X86_64.originalInputs (timerCall h e u).cpu)).2 at output
  rw [h.config e u v] at output
  have steps : SetLossTimer.RFC9002.Registered.steps (timerOS os).profile = 370 := by cases os <;> rfl
  refine ⟨es,t,⟨raw,fetched⟩,Nat.le_trans limit (Nat.le_of_eq steps),?_,Option.some.inj w.status,w.abi,output,w.access,w.plan⟩
  exact Option.some.inj raw.2


end Quic.OnAck.X86_64
