import Expected.QuicConnTellLookupCall
import Expected.QuicConnTellX86Platform
import Expected.QuicStreamAtX86

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def lookupOS : OS → StreamAt.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def lookupLoad {os : OS} (l : Load os.profile) : Load (lookupOS os).profile := by
  cases os <;> exact l

def lookupRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es : List StreamAt.Registered.TraceEvent, es.length = 8 ∧
    StreamAt.X86_64.Fetched l.actualEntry s es t

abbrev StreamAtCall {os : OS} (l : Load os.profile) (s : Cpu) (es : List StreamAt.Registered.TraceEvent) (t : Cpu) :=
  StreamAtRun (StreamAt.X86_64.registered (lookupOS os)) (lookupLoad l) s es t

def lookupWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : StreamAtLog) : Prop :=
  StreamAtCall (a.calls (lookupSite os.profile)) s es t ∧
    (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s =
      lookupKey os.profile a.b a.calls

def lookupChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withStreamAt rest (lookupRaw (a.calls (lookupSite os.profile))) (lookupWitness a)

end Quic.ConnTell.X86_64
