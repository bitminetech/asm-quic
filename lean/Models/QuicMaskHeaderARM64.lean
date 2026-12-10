import Arm64.Trusted.ISA.Semantics

namespace Quic.MaskHeader.ARM64

open Arm64

abbrev Word64 := BitVec 64

def words : List (BitVec 32) :=
  [0xf9400009, 0xf940002a, 0xd37df14a, 0xd280002b, 0x9aca216b, 0xd100056b,
   0xd378dd6b, 0xd343fd2c, 0x927c018c, 0xd240118c, 0xaa0c016b, 0xf940004a,
   0x8a0a016b, 0xca0b0129, 0xf9000009, 0xd2800000, 0xd65f03c0]

def program (base : Word64) : Program := Program.ofWords base words

def HasImage (base : Word64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

abbrev Access := Word64 × Nat
abbrev Event := Word64 × Option Access × Option Access

def observe (s : State) (i : Instr) : Event :=
  (s.pc,
   match i with
   | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr base) offset) =>
       some (s.readReg64 (.gpr base) + offset, 8)
   | _ => none,
   match i with
   | .str .X64 (.gpr _) (.Offset (.gpr base) offset) => some (s.readReg64 (.gpr base) + offset, 8)
   | _ => none)

inductive Fetched (prog : Program) : State → List Event → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

end Quic.MaskHeader.ARM64
