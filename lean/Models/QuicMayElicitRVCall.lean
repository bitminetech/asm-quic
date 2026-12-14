import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.MayElicit.RVCall

open LeanRV64D
open Quic.RISCV64.LinuxRAM

/-- The only supported operation at the nested call site is a direct JAL.
    The instruction supplies both the destination register and displacement. -/
def dispatch : instruction → SailM ExecutionResult
  | .JAL (imm, rd) => Quic.RVPlatform.execute_JAL imm rd
  | _ => pure (.Illegal_Instruction ())

def afterCall (s : RAMMachine) (pc target : Address) : RAMMachine :=
  put (put (put (put s .nextPC (pc + 4)) .nextPC target) .x1 (pc + 4)) .PC target

end Quic.MayElicit.RVCall
