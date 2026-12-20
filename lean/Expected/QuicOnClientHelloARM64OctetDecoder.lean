import Expected.QuicOnClientHelloByteDecoder
import Expected.QuicOnClientHelloARM64Platform
import Expected.QuicRd8ARM64Baseline

namespace Quic.OnClientHello.ARM64.Octet
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.Rd8.ARM64.LoadedEntry .linux
  | .macos => Quic.Rd8.ARM64.LoadedEntry .macos
  | .windows => Quic.Rd8.ARM64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := reg s 30
  ∃ es, Quic.Rd8.ARM64.Fetched (Quic.Rd8.ARM64.program (a.b.child .rd8)) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.pc = dest

def decoderWitness {os : OS} (a : Invocation os) (s t : Arm64.State)
    (es : List Quic.Rd8.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .rd8 ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Rd8.ARM64.expectedTrace (a.b.child .rd8) s ∧
    Quic.Rd8.ARM64.Fetched (Quic.Rd8.ARM64.program (a.b.child .rd8)) s es t ∧
    Quic.Rd8.ARM64.NormalReturn s t ∧ t.mem = Quic.Rd8.ARM64.referenceMemory s ∧
    es.length ≤ 7

def decodedChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withByteDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.OnClientHello.ARM64.Octet
