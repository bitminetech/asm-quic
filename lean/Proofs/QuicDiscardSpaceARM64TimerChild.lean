import Expected.QuicDiscardSpaceARM64TimerRun
import Proofs.QuicSetLossTimerRFCARM64Baseline
import Proofs.QuicDiscardSpaceARM64TimerAdmit
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem timer_total (target : SetLossTimer.RFC9002.ARM64.OS) : SetLossTimer.RFC9002.Registered.Total (SetLossTimer.RFC9002.ARM64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.ARM64.linux_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.ARM64.windows_baseline_equal.terminationAndBounds
  · exact SetLossTimer.RFC9002.ARM64.macos_baseline_equal.terminationAndBounds

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    (m : Bytes) (es : List TimerEvent) (t : State) : Prop where
  run : TimerRun d s es t
  bound : es.length ≤ 365
  pc : t.pc = linkPC (buffers a) .timer
  status : PTOPeriod.ARM64.ptr t 0 = 0
  abi : SetLossTimer.RFC9002.ARM64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.ARM64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timerInput m (connIndex (bytes a.initial.mem) (buffers a)))).2
  access : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).scheduled (timerCall h e u) es

theorem TimerStart.checked_timer (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    {m : Bytes} (v : View (buffers a) (arena a s) m)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    ∃ es t, TimerResult h e u m es t := by
  obtain ⟨t,es,w⟩ := timer_total (timerOS os) (timerCall h e u) admit
  have raw := w.returns
  have fetched := w.retired
  have limit := w.limit
  have output := w.output
  let q := timerCall h e u
  have eb : q.load.base = (d.load .timer).actualEntry := (timer_base u).trans u.entry
  have er : q.load.ret = continuation (d.load .timer) := (timer_ret u).trans u.link
  change SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance)
    (fun v => some v.pc = some q.load.ret) s t at raw
  change SetLossTimer.RFC9002.ARM64.LinkedFetched q.load.base s es t at fetched
  rw [er] at raw
  rw [eb] at fetched
  change SetLossTimer.RFC9002.ARM64.Output q t (SetLossTimer.RFC9002.reference (SetLossTimer.RFC9002.ARM64.Invocation.cfg (timerCall h e u))).2 at output
  rw [h.config e u v] at output
  have steps : SetLossTimer.RFC9002.Registered.steps (timerOS os).profile = 365 := by cases os <;> rfl
  refine ⟨es,t,⟨raw,fetched⟩,Nat.le_trans limit (Nat.le_of_eq steps),?_,Option.some.inj w.status,w.abi,output,w.access,w.plan⟩
  exact (Option.some.inj raw.2).trans (continuation_eq (bound_calls e d) _)

end Quic.DiscardSpace.Machine.ARM64
