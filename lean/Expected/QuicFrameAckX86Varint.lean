import Expected.QuicFrameAckVarint
import Expected.QuicFrameAckX86Platform
import Expected.QuicVgetX86_64Baseline

namespace Quic.FrameAck.X86_64
open X86
open Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.Vget.X86_64.LoadedEntry .linux
  | .macos => Quic.Vget.X86_64.LoadedEntry .macos
  | .windows => Quic.Vget.X86_64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def singleReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.Vget.X86_64.Fetched (a.b.child .single) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.rip = dest

def singleWitness {os : OS} (a : Invocation os) (s t : Cpu)
    (es : List Quic.Vget.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .single ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Vget.X86_64.expectedTrace (a.b.child .single) s ∧
    Quic.Vget.X86_64.Fetched (a.b.child .single) s es t ∧
    Quic.Vget.X86_64.NormalReturn s t ∧ t.mem = Quic.Vget.X86_64.referenceMemory s ∧
    es.length ≤ Quic.Vget.X86_64.expectedSteps

def singleChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withSingle rest (singleReturn a) (singleWitness a)

end Quic.FrameAck.X86_64
