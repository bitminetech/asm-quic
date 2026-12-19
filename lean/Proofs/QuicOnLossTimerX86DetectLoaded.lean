import Proofs.QuicOnLossTimerX86DetectCall
import Proofs.QuicOnLossTimerDetectorReach
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {b : DetectLoss.Machine.X86_64.Invocation (detectOS os)}

theorem detect_profile (os : OS) : (detectOS os).profile = os.profile := by cases os <;> rfl

theorem DetectStart.loaded (h : DetectStart a q s) (e : Loaded load a) (env : DetectEnv a)
    (ctx : DetectContext a s b) : DetectLoss.Machine.X86_64.Loaded (detectLoad a) b := by
  have g := e.geometry
  have incoming := env.incoming s h.stable
  have wrapper := env.wrapper s h.stable
  have pc := detect_entry e
  have ret := detect_return e
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,h.pc,pc]
  · rw [ctx.initial];exact h.running
  · rw [ctx.initial,ctx.storage];exact incoming
  · rw [ctx.storage];exact ret
  · rw [ctx.initial];exact wrapper
  · rw [ctx.storage,detect_profile];exact g.detectLayout env.layout
  · rw [ctx.initial,h.sp,g.child_aligned];cases os <;> rfl
  · rw [ctx.initial];exact h.clear
  · rw [ctx.storage,ctx.executable,detect_profile];exact env.executable
  · rw [← ret];exact (e.executable _ (g.resumeInside 1)).2
  · rw [ctx.storage,ctx.readable,detect_profile]
    exact fun v scope => e.readable v (g.detectReadable scope)
  · rw [ctx.storage,ctx.writable,detect_profile]
    exact fun v scope => e.writable v (timer_allowed (g.detectMutable scope))

end Quic.OnLossTimer.X86_64
