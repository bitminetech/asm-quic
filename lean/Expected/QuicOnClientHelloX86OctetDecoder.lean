import Expected.QuicOnClientHelloByteDecoder
import Expected.QuicOnClientHelloX86Platform
import Expected.QuicRd8X86Baseline

namespace Quic.OnClientHello.X86_64.Octet
open X86
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.Rd8.X86_64.LoadedEntry .linux
  | .macos => Quic.Rd8.X86_64.LoadedEntry .macos
  | .windows => Quic.Rd8.X86_64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.Rd8.X86_64.Fetched (a.b.child .rd8) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.rip = dest

def decoderWitness {os : OS} (a : Invocation os) (s t : Cpu)
    (es : List Quic.Rd8.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .rd8 ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Rd8.X86_64.expectedTrace (a.b.child .rd8) s ∧
    Quic.Rd8.X86_64.Fetched (a.b.child .rd8) s es t ∧
    Quic.Rd8.X86_64.NormalReturn s t ∧ t.mem = Quic.Rd8.X86_64.referenceMemory s ∧
    es.length ≤ 6

def decodedChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withByteDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.OnClientHello.X86_64.Octet
