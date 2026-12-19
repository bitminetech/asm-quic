import Proofs.QuicOnLossTimerARM64TimerChild
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerARM64TimerEnv
import Expected.QuicOnLossTimerARM64TimerRun

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a k s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

open Quic.SetLossTimer.RFC9002.ARM64 (ProbeScratch applyStackWords timer_schedule_equal)

theorem stack_permissions (s : State) (words : List (Address × Address)) :
    MemoryFrame (fun _ => True) s.mem (applyStackWords s words) := by
  unfold applyStackWords
  suffices ∀ m : Memory, MemoryFrame (fun _ => True) m
      (words.foldl (fun m (p,v) => m.write64 p v) m) from this s.mem
  induction words with
  | nil => exact fun m => MemoryFrame.refl _ m
  | cons head tail ih =>
    intro m
    rw [List.foldl_cons]
    exact (MemoryFrame.word _ _ _ (fun _ _ => trivial)).trans (ih _)

theorem probe_permissions {sp : Address} {m n : Memory} (w : ProbeScratch sp m n) :
    MemoryFrame (fun _ => True) m n := by
  induction w with
  | same => exact MemoryFrame.refl _ _
  | index _ _ ih | result _ _ ih =>
    exact ih.trans (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.permissions (r : TimerResult h e u m es t)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (fun _ => True) s.mem t.mem := by
  let q := timerCall h e u
  obtain ⟨before,y,ran,scratch,wr,pc,_⟩ := timer_schedule_equal q.load.base s admit.initial
  have apart : SetLossTimer.RFC9002.Outside q.load.base
      (SetLossTimer.RFC9002.ARM64.spaceBase q.load.base)
      (SetLossTimer.RFC9002.ARM64.ptoBase q.load.base) q.load.ret := by
    have sep := admit.layout.separateReturn
    cases os <;> exact sep
  have fy : SetLossTimer.RFC9002.First SetLossTimer.RFC9002.ARM64.advance
      (fun v => some v.pc = some q.load.ret) s y := by
    simp only [Option.some.injEq]
    exact ⟨ran.untilReturn apart,pc.trans admit.link⟩
  have ret : q.load.ret = a.b.resume os.profile k.index := (timer_ret u).trans (u.returns e.bound)
  rw [ret] at fy
  rw [r.run.1.unique fy,wr]
  exact ((stack_permissions _ _).trans (probe_permissions scratch)).trans
    (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.frame (r : TimerResult h e u m es t)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (timerWrite os.profile a.b) s.mem t.mem := by
  have perm := r.permissions admit
  refine ⟨?_,perm.perm,perm.readable⟩
  intro v free
  have same : t.mem.cells v = s.mem.cells v := by
    apply r.output.2.1
    · change ∀ j < 80, v ≠ SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 j
      rw [h.frame_eq]
      exact fun j hj eq => free (.inr (eq.symm ▸ timer_stack_address e hj))
    · change ∀ j < 8, v ≠ PTOPeriod.ARM64.ptr s 0 + lossTimerOffset + BitVec.ofNat 64 j
      rw [h.args.1]
      exact fun j hj eq => free (.inl (eq.symm ▸ offset_in e.geometry.state e.geometry.timerWord hj))
  unfold Memory.read8
  rw [same]


end Quic.OnLossTimer.ARM64
