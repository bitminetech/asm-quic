import Expected.QuicMayElicitX86Trace

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract Resources
open Quic.RingFree.X86_64 (OS modeledTrace runFetched)
open Quic.RingFree.Registered (TraceEvent fetchSites)

def observedRing (p : Profile) (trace : List TraceEvent) : List (Option (List Event)) :=
  (fetchSites p).zipWith (fun site event =>
    some (⟨Access.fetch, event.1, site.2⟩ ::
      (event.2.1.toList.map fun (a, n) => ⟨Access.read, a, n⟩) ++
      (event.2.2.toList.map fun (a, n) => ⟨Access.write, a, n⟩))) trace

def observed (p : Profile) (base : Val) (s c r u : Cpu) :=
  block (fetched base) (fetch base) s 8 ++
    observedRing p (modeledTrace c) ++
    block (middleFetched (base + 38)) (middleFetch (base + 38)) r 24 ++
    block (exitFetched (base + 38 + 109)) (exitFetch (base + 38 + 109)) u 5

def scheduled (p : Profile) (k : Key) :=
  (prefixRows p).map (fun row => some ((row.spans p .gate).map (Span.event k))) ++
  (ringRows p).map (fun row => some ((row.spans p .ring).map (Span.event k))) ++
  (suffixRows p).map (fun row => some ((row.spans p .gate).map (Span.event k)))

def TraceExpected (os : OS) : Prop :=
  ∀ load base g s, ExecutionEntry os load base g s →
    ∀ c r u, fetched base s 8 = some c → runFetched load.actualEntry c 7 = some r →
      middleFetched (base + 38) r 24 = some u →
      let obs := observed os.profile base s c r u
      obs.length = steps os.profile ∧
      obs = scheduled os.profile (gateKey s base load.actualEntry)

def LinuxTrace := TraceExpected .linux
def WindowsTrace := TraceExpected .windows
def MacosTrace := TraceExpected .macos

end Quic.MayElicit.X86Frame
