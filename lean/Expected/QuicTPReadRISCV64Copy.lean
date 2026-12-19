import Expected.QuicTPReadCopy
import Expected.QuicTPReadRISCV64Platform
import Expected.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.TPRead.Registered

def copyReturn (_a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
    ∃ es, Quic.Copy.RISCV64.ObservedReplay s es t ∧ t.regs.get? .PC = some dest ∧
      ∀ ev ∈ es, ev.pc ≠ dest

def copyWitness (a : Invocation) (s t : RAMMachine) (es : CopyTrace) : Prop :=
  ∃ i : Site .linuxRV, (callSite i).kind = .copy ∧
    let load := a.calls i
    let model := Quic.Copy.RISCV64.registered
    let out : Quic.Copy.RISCV64.Output := ⟨t,a.physical⟩
    ∃ input : Quic.Copy.RISCV64.Input,
      input.call.state = s ∧ input.physicalAt = a.physical ∧ input.map = mapping a s ∧
      (input.call.remaining input.map).toNat = 16 ∧ model.entry load input ∧
      model.run load input es out ∧ model.abi load input out ∧ model.frame load input out ∧
      t.regs.get? .x10 = some 0 ∧ es.length ≤ 121

def copyChildren (a : Invocation) := copies (copyReturn a) (copyWitness a)

end Quic.TPRead.RISCV64
