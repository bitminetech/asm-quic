import Proofs.QuicOnLossTimerX86DetectLoaded
import Proofs.QuicDetectLossX86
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

variable {z : DetectEnv a} {b : DetectLoss.Machine.X86_64.Invocation (detectOS os)} {es : DetectLog}

theorem DetectContext.agree {b' : DetectLoss.Machine.X86_64.Invocation (detectOS os)} (ctx : DetectContext a s b)
    (ctx' : DetectContext a s b') (stable : DetectStable a s)
    (raw : DetectLoss.Machine.X86_64.rawReturn b' (z.grant ctx' stable).deploy t) :
    DetectLoss.Machine.X86_64.rawReturn b (z.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg DetectLoss.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have readable := ctx.readable.trans ctx'.readable.symm
  have writable := ctx.writable.trans ctx'.writable.symm
  have executable := ctx.executable.trans ctx'.executable.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases readable
  cases writable
  cases executable
  unfold DetectLoss.Machine.X86_64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : DetectLoss.Machine.X86_64.stepAt _ (z.grant ctx' stable).deploy =
      DetectLoss.Machine.X86_64.stepAt _ (z.grant ctx stable).deploy := by
    funext u v
    apply propext
    apply exists_congr
    intro k
    cases k with
    | none => rfl
    | some site =>
      cases site with
      | space | record | congestion | persistent => rfl
      | retire =>
        constructor <;> rintro ⟨place,v,hc,frame,run⟩ <;>
          exact ⟨place,v,⟨hc.initial,hc.caller,hc.storage,hc.readable,hc.writable,hc.executable⟩,frame,run⟩
  rw [← steps]
  exact raw.1

theorem DetectRun.unique {v : Cpu} (h : DetectRun z s es t)
    (other : detectRaw z s v) : t = v := by
  obtain ⟨b,ctx,stable,ready,run,_⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := DetectLoss.Machine.X86_64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (z := z) ctx' stable raw)

end Quic.OnLossTimer.X86_64
