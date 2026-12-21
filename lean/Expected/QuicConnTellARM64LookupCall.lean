import Expected.QuicConnTellLookupCall
import Expected.QuicConnTellARM64Platform
import Expected.QuicStreamAtARM64

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def lookupOS : OS → StreamAt.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def lookupLoad {os : OS} (l : Load os.profile) : Load (lookupOS os).profile := by
  cases os <;> exact l

def lookupRaw {os : OS} (l : Load os.profile) (s t : Arm64.State) : Prop :=
  ∃ es : List StreamAt.Registered.TraceEvent, es.length = 8 ∧
    Quic.Rd8.ARM64.Fetched (StreamAt.ARM64.program l.actualEntry) s es t

abbrev StreamAtCall {os : OS} (l : Load os.profile) (s : Arm64.State) (es : List StreamAt.Registered.TraceEvent) (t : Arm64.State) :=
  StreamAtRun (StreamAt.ARM64.registered (lookupOS os)) (lookupLoad l) s es t

def lookupWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : StreamAtLog) : Prop :=
  StreamAtCall (a.calls (lookupSite os.profile)) s es t ∧
    (StreamAt.ARM64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s =
      lookupKey os.profile a.b a.calls

def lookupChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withStreamAt rest (lookupRaw (a.calls (lookupSite os.profile))) (lookupWitness a)

end Quic.ConnTell.ARM64
