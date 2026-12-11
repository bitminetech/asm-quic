import Expected.QuicTPIntRISCV64Copy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def CopyCursorExpected : Prop :=
  ∀ s base stage v, CopyEntry s base stage v →
    s.regs.get? .x10 = some v.pointers.dst →
    let t := copyDone s base stage v
    t.regs.get? .x10 = some (v.pointers.dst + BitVec.ofNat 64 v.wire.length) ∧
    t.regs.get? .x12 = some 0

end Quic.TPInt.RISCV64
