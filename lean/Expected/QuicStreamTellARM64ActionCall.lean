import Expected.QuicStreamTellActionCall
import Expected.QuicStreamTellARM64Platform
import Expected.QuicActionARM64

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def actionOS : OS → Action.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def actionLoad (os : OS) (l : Load os.profile) : Load (actionOS os).profile := by
  cases os <;> exact l

def actionInput {os : OS} (a : Invocation os) (s : Arm64.State) : Action.ARM64.Input :=
  ⟨s,a.b.capacity⟩

def throughAction {os : OS} (_a : Invocation os) (s t : Arm64.State) (es : ActionLog) : Prop :=
  Action.ARM64.Executes s.pc (s.readReg64 .lr) es s t

structure ActionRun {os : OS} (a : Invocation os) (i : Fin 5) (s t : Arm64.State) (es : ActionLog) : Prop where
  entry : Action.ARM64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s)
  ran : throughAction a s t es

def actionChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withAction rest (fun s t => ∃ es, throughAction a s t es)
    (fun s t es => ∃ i, ActionRun a i s t es)

end Quic.StreamTell.ARM64
