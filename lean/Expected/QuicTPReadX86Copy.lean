import Expected.QuicTPReadCopy
import Expected.QuicTPReadX86Platform
import Expected.QuicCopyX86Baseline

namespace Quic.TPRead.X86_64
open X86
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)
open Quic.Baseline (Address)

def copyOS : OS → Quic.Copy.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def copyLoad : (os : OS) → Load os.profile → Load (copyOS os).profile
  | .linux,l => l
  | .windows,l => l
  | .macos,l => l

/-- The CPU must reach the live return address for the first time. -/
def copyReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.Copy.X86_64.Executes (a.b.child .copy) es s t ∧ t.rip = dest ∧
    ∀ ev ∈ es, ev.fetch.address ≠ dest

def copyWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : CopyTrace) : Prop :=
  ∃ i : Site os.profile, (callSite i).kind = .copy ∧
    let load := copyLoad os (a.calls i)
    let model := Quic.Copy.X86_64.registered (copyOS os)
    ∃ input : Quic.Copy.X86_64.Loaded (copyOS os) load,
      input.cpu = s ∧ input.entry.count = 16 ∧ model.entry load ⟨load,input⟩ ∧
      model.run load ⟨load,input⟩ es t ∧ model.abi load ⟨load,input⟩ t ∧
      model.frame load ⟨load,input⟩ t ∧ t.regs.rax = 0 ∧ es.length ≤ 20

def copyChildren {os : OS} (a : Invocation os) := copies (copyReturn a) (copyWitness a)

end Quic.TPRead.X86_64
