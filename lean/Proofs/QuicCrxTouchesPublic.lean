import Proofs.QuicCrxTouchesARM64Bytes
import Proofs.QuicCrxTouchesX86Bytes
import Proofs.QuicCrxTouchesRISCV64Bytes

namespace Quic.CrxTouches

inductive ISA where
  | arm64 | x86_64 | riscv64

/-- Instruction sites exhibited by the fetched executions for the three ISAs. -/
def sites (isa : ISA) (mem : Registered.Bytes) (args : Registered.Inputs) : List Nat :=
  let inspection := (scan (Registered.interval mem args.query) (Registered.received mem args.ranges)).1
  match isa with
  | .arm64 => [0,1,2] ++ ARM64.path inspection ++ [11,12,13]
  | .x86_64 => [0,3,6,10,14] ++ X86_64.path inspection ++ [42,45,47]
  | .riscv64 => [0,2,4,6,8] ++ RISCV64.path inspection ++ [34,36,38]

theorem publicSites (isa : ISA) (args : Registered.Inputs) (left right : Registered.Bytes)
    (same : Registered.PublicInputs left right args) :
    sites isa left args = sites isa right args := by
  simp only [sites, scan_public args left right same]

theorem publicValue (args : Registered.Inputs) (left right : Registered.Bytes)
    (same : Registered.PublicInputs left right args) :
    Registered.value left args = Registered.value right args := by
  unfold Registered.value
  simp only [← scan_result, scan_public args left right same]

theorem outputIndependent (args : Registered.Inputs) (left right : Registered.Bytes)
    (same : Registered.PublicInputs left right args)
    (addr : Quic.Reference.CrxTouches.Word) (inside : (addr - args.output).toNat < 8) :
    Registered.resultBytes left args addr = Registered.resultBytes right args addr := by
  simp only [Registered.resultBytes, Registered.write64, if_pos inside,
    publicValue args left right same]

end Quic.CrxTouches
