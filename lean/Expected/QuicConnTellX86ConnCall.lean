import Expected.QuicConnTellConnCall
import Expected.QuicConnTellX86Platform
import Expected.QuicConnHandleX86

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def connOS : OS → ConnHandle.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def connLoad {os : OS} (l : Load os.profile) : Load (connOS os).profile := by
  cases os <;> exact l

def connRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es : List ConnHandle.Registered.TraceEvent, es.length = 11 ∧
    ConnHandle.X86_64.Fetched l.actualEntry s es t

abbrev ConnHandleCall {os : OS} (l : Load os.profile) (s : Cpu) (es : List ConnHandle.Registered.TraceEvent) (t : Cpu) :=
  ConnHandleRun (ConnHandle.X86_64.registered (connOS os)) (connLoad l) s es t

def connWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : ConnHandleLog) : Prop :=
  ∃ (closing : Bool) (output : Quic.Baseline.Address), ConnHandleCall (a.calls (connSite os.profile closing)) s es t ∧
    (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls output

def connChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withConnHandle rest (connRaw (a.calls (connSite os.profile false))) (connWitness a)

end Quic.ConnTell.X86_64
