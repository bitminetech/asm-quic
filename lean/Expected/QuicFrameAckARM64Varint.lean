import Expected.QuicFrameAckVarint
import Expected.QuicFrameAckARM64Platform
import Expected.QuicVgetARM64Baseline

namespace Quic.FrameAck.ARM64
open Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)

def RegisteredEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.Vget.ARM64.LoadedEntry .linux
  | .macos => Quic.Vget.ARM64.LoadedEntry .macos
  | .windows => Quic.Vget.ARM64.LoadedEntry .windows

/-- Stop on the first visit to the return PC supplied by the caller. -/
def singleReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := reg s 30
  ∃ es, Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program (a.b.child .single)) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.pc = dest

def singleWitness {os : OS} (a : Invocation os) (s t : Arm64.State)
    (es : List Quic.Vget.TraceEvent) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .single ∧
    RegisteredEntry os (a.calls i) s ∧
    es = Quic.Vget.ARM64.expectedTrace (a.b.child .single) s ∧
    Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program (a.b.child .single)) s es t ∧
    Quic.Vget.ARM64.NormalReturn s t ∧ t.mem = Quic.Vget.ARM64.referenceMemory s ∧
    es.length ≤ Quic.Vget.ARM64.expectedSteps

def singleChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withSingle rest (singleReturn a) (singleWitness a)

end Quic.FrameAck.ARM64
