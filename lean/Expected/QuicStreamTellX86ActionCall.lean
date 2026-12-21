import Expected.QuicStreamTellActionCall
import Expected.QuicStreamTellX86Platform
import Expected.QuicActionX86_64

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def actionOS : OS → Action.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def actionLoad (os : OS) (l : Load os.profile) : Load (actionOS os).profile := by
  cases os <;> exact l

def actionInput {os : OS} (a : Invocation os) (s : Cpu) : Action.X86_64.Input :=
  ⟨s,a.b.capacity,a.readable,a.writable,a.executable⟩

def throughAction {os : OS} (a : Invocation os) (s t : Cpu) (es : ActionLog) : Prop :=
  Action.X86_64.Executes s.rip (s.mem.readSize .q s.regs.rsp) (actionInput a s) es s t

structure ActionRun {os : OS} (a : Invocation os) (i : Fin 5) (s t : Cpu) (es : ActionLog) : Prop where
  entry : Action.X86_64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s)
  ran : throughAction a s t es

def actionChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withAction rest (fun s t => ∃ es, throughAction a s t es)
    (fun s t es => ∃ i, ActionRun a i s t es)

end Quic.StreamTell.X86_64
