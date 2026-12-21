import Expected.QuicConnTellConnCall
import Expected.QuicConnTellARM64Platform
import Expected.QuicConnHandleARM64

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def connOS : OS → ConnHandle.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def connLoad {os : OS} (l : Load os.profile) : Load (connOS os).profile := by
  cases os <;> exact l

def connRaw {os : OS} (l : Load os.profile) (s t : Arm64.State) : Prop :=
  ∃ es : List ConnHandle.Registered.TraceEvent, es.length = 13 ∧
    ConnHandle.ARM64.Fetched (ConnHandle.ARM64.program l.actualEntry) s es t

abbrev ConnHandleCall {os : OS} (l : Load os.profile) (s : Arm64.State) (es : List ConnHandle.Registered.TraceEvent) (t : Arm64.State) :=
  ConnHandleRun (ConnHandle.ARM64.registered (connOS os)) (connLoad l) s es t

def connWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : ConnHandleLog) : Prop :=
  ∃ (closing : Bool) (output : Quic.Baseline.Address), ConnHandleCall (a.calls (connSite os.profile closing)) s es t ∧
    (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls output

def connChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withConnHandle rest (connRaw (a.calls (connSite os.profile false))) (connWitness a)

end Quic.ConnTell.ARM64
