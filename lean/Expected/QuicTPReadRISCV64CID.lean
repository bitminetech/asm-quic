import Expected.QuicTPReadCID
import Expected.QuicTPReadRISCV64Platform
import Expected.QuicCidIsRISCV64Baseline

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.TPRead.Registered
open Quic.Put24.Contract (Load)

/-- The comparison reads newly staged bytes in the reader's private frame.
    Protect the current contents of every physical byte except its result. -/
def cidFootprint (a : Invocation) (n : Nat) : Prop :=
  ∀ i < 8, n ≠ (a.physical (a.b.fp .linuxRV + 168) + BitVec.ofNat 64 i).toNat

def cidGuest (a : Invocation) (s : RAMMachine) : Quic.Equal.RISCV64.PlatformState :=
  ⟨s,mapping a s,a.physical,cidFootprint a⟩

def cidTail (b : Buffers) : Address := b.child .cid - 21424

/-- Execute the linked comparison, including any tail transfer, through
    the first return to the address held by the live caller. -/
def cidReturn (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
  ∃ es, Quic.CidIs.RISCV64.Invocation (cidTail a.b) s es t ∧
    t.regs.get? .PC = some dest ∧ ∀ event ∈ es, event.pc ≠ dest

def cidWitness (a : Invocation) (s t : RAMMachine) (es : CIDTrace) : Prop :=
  ∃ i : Site .linuxRV, (callSite i).kind = .cid ∧
    let load := (a.calls i)
    let guest := cidGuest a s
    let out := {guest with cpu := t}
    Quic.CidIs.RISCV64.BaselineEntry load guest ∧
    Quic.CidIs.RISCV64.observes load guest es out ∧
    Quic.CidIs.RISCV64.transfer (Quic.CidIs.RISCV64.nativeKey load guest)
      guest.mapping a.physical guest.footprint s es t ∧
    Quic.CidIs.RISCV64.visibleMemory load guest out ∧
    t.regs.get? .x10 = some 0 ∧ es.length ≤ 9 * (Quic.CidIs.RISCV64.key load guest).count + 19

def cidChildren (a : Invocation) (rest : Children RAMMachine) :=
  withCID rest (cidReturn a) (cidWitness a)

end Quic.TPRead.RISCV64
