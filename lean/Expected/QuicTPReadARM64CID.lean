import Expected.QuicTPReadCID
import Expected.QuicTPReadARM64Platform
import Expected.QuicCidIsARM64Baseline

namespace Quic.TPRead.ARM64
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)
open Quic.Baseline (Address)

def cidOS : OS → Quic.CidIs.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def cidLoad : (os : OS) → Load os.profile → Load (cidOS os).profile
  | .linux,l => l
  | .windows,l => l
  | .macos,l => l

def cidTail (b : Buffers) : Address := b.child .cid - 24640

/-- Execute the linked comparison, including any tail transfer, through
    the first return to the address held by the live caller. -/
def cidReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := reg s 30
  ∃ es, Quic.CidIs.ARM64.Invocation (a.b.child .cid) (cidTail a.b) es s t ∧
    t.pc = dest ∧ ∀ event ∈ es, event.1 ≠ dest

def cidWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : CIDTrace) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .cid ∧
    let load := (cidLoad os (a.calls i))
    Quic.CidIs.ARM64.BaselineEntry (cidOS os) load s ∧
    Quic.CidIs.ARM64.observes (os := cidOS os) load s es t ∧
    Quic.CidIs.ARM64.transfer (os := cidOS os) load s es t ∧
    Quic.CidIs.ARM64.visibleMemory s t ∧
    t.readReg64 .x0 = 0 ∧ es.length ≤ 7 * (Quic.CidIs.ARM64.count s).toNat + 21

def cidChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withCID rest (cidReturn a) (cidWitness a)

end Quic.TPRead.ARM64
