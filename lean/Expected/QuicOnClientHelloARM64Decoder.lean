import Expected.QuicOnClientHelloDecoder
import Expected.QuicOnClientHelloARM64Platform
import Expected.QuicRd16ARM64Baseline

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.Rd16.ARM64.LoadedEntry .linux
  | .macos => Quic.Rd16.ARM64.LoadedEntry .macos
  | .windows => Quic.Rd16.ARM64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := reg s 30
  ∃ es, Quic.Rd16.ARM64.Fetched (Quic.Rd16.ARM64.program (a.b.child .rd16)) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.pc = dest

def decoderWitness {os : OS} (a : Invocation os) (s t : Arm64.State)
    (es : List Quic.Rd16.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .rd16 ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Rd16.ARM64.expectedTrace (a.b.child .rd16) s ∧
    Quic.Rd16.ARM64.Fetched (Quic.Rd16.ARM64.program (a.b.child .rd16)) s es t ∧
    Quic.Rd16.ARM64.NormalReturn s t ∧ t.mem = Quic.Rd16.ARM64.referenceMemory s ∧
    es.length ≤ 9

def decodedChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.OnClientHello.ARM64
