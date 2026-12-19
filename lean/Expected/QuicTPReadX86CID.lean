import Expected.QuicTPReadCID
import Expected.QuicTPReadX86Platform
import Expected.QuicCidIsX86_64Baseline

namespace Quic.TPRead.X86_64
open X86
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)
open Quic.Baseline (Address)

def cidOS : OS → Quic.CidIs.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def cidLoad : (os : OS) → Load os.profile → Load (cidOS os).profile
  | .linux,l => l
  | .windows,l => l
  | .macos,l => l

def cidTail (b : Buffers) : Address := b.child .cid - 24064

/-- Execute the linked comparison, including any tail transfer, through
    the first return to the address held by the live caller. -/
def cidReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.CidIs.X86_64.Invocation (a.b.child .cid) (cidTail a.b) es s t ∧
    t.rip = dest ∧ ∀ event ∈ es, event.pc ≠ dest

def cidWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : CIDTrace) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .cid ∧
    let load := (cidLoad os (a.calls i))
    Quic.CidIs.X86_64.BaselineEntry (cidOS os) load s ∧
    Quic.CidIs.X86_64.observes (os := cidOS os) load s es t ∧
    Quic.CidIs.X86_64.transfer (os := cidOS os) load s es t ∧
    Quic.CidIs.X86_64.visibleMemory s t ∧
    t.regs.rax = 0 ∧ es.length ≤ 10 * (Quic.CidIs.X86_64.count s).toNat + 21

def cidChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withCID rest (cidReturn a) (cidWitness a)

end Quic.TPRead.X86_64
