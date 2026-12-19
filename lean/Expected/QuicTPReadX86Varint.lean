import Expected.QuicTPReadVarint
import Expected.QuicTPReadX86Platform
import Expected.QuicVgetX86_64Baseline

namespace Quic.TPRead.X86_64
open X86
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.Vget.X86_64.LoadedEntry .linux
  | .macos => Quic.Vget.X86_64.LoadedEntry .macos
  | .windows => Quic.Vget.X86_64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.Vget.X86_64.Fetched (a.b.child .varint) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.rip = dest

def decoderWitness {os : OS} (a : Invocation os) (s t : Cpu)
    (es : List Quic.Vget.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .varint ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Vget.X86_64.expectedTrace (a.b.child .varint) s ∧
    Quic.Vget.X86_64.Fetched (a.b.child .varint) s es t ∧
    Quic.Vget.X86_64.NormalReturn s t ∧ t.mem = Quic.Vget.X86_64.referenceMemory s ∧
    es.length ≤ Quic.Vget.X86_64.expectedSteps

def decodedChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.TPRead.X86_64
