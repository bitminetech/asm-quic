import Models.AsmCrypto.X86SHA256Decode
import Models.AsmCrypto.DataAccess

namespace Crypto.X86_64
open X86
open Crypto.ARM64.Imported (DataAccess)

def operandAccess (s : Cpu) (nr : Val) (write : Bool) (sz : Size) : Operand → List DataAccess
  | .mem ea => [⟨write, ea.addr s nr, sz.bytes⟩]
  | _ => []

/-- Architectural data operands, evaluated at the actual pre-instruction CPU.
Read-modify-write forms report both accesses. Instruction fetches are accounted
for separately by `Execution.fetch_authorized`. -/
def dataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let src := operandAccess s nr false
  let dst := operandAccess s nr true
  let sp := s.regs.get .rsp
  match i.op with
  | .mov sz d v => some (src sz v ++ dst sz d)
  | .movx _ _ sz _ v => some (src sz v)
  | .bin k sz d v =>
    let writes := match k with | .cmp | .test => [] | _ => dst sz d
    some (src sz d ++ src sz v ++ writes)
  | .rot _ sz d _ | .shift _ sz d _ | .un _ sz d => some (src sz d ++ dst sz d)
  | .push .q (.reg ..) => some [⟨true,sp-8,8⟩]
  | .pop .q (.reg ..) | .ret => some [⟨false,sp,8⟩]
  | .lea .. | .bswap .. | .jmp (.rel _) | .jcc .. => some []
  | _ => none

/-- Execution paired with the exact ordered operand observations. -/
inductive ObservedExecution (base : Val) : Cpu → List (Val × Instr × List DataAccess) → Cpu → Prop where
  | nil (s) : ObservedExecution base s [] s
  | cons {s next out i accesses tail} (fetched : fetch base s = some i)
      (executed : stepLoaded base s = some next) (observed : dataAccesses i s = some accesses)
      (rest : ObservedExecution base next tail out) :
      ObservedExecution base s ((s.rip,i,accesses) :: tail) out

abbrev Event := Val × Instr × List DataAccess

def ImageLoaded (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.size → mem.read (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

def isReturn (i : Instr) : Bool := match i.op with
  | .ret => true
  | _ => false

def stepInside (base : Val) (s : Cpu) : Option Cpu := do
  guard (!s.stopped)
  let i ← fetch base s
  guard (!isReturn i)
  return X86.step i s

/-- Check the first return is executed on precisely the given instruction.
An early return, exhaustion before RET or failed fetch has no result. -/
def returnAt (base : Val) : Nat → Cpu → Option Cpu
  | 0, _ => none
  | n+1, s => do
    guard (!s.stopped)
    let i ← fetch base s
    if isReturn i then
      guard (n = 0)
      return X86.step i s
    returnAt base n (X86.step i s)

end Crypto.X86_64
