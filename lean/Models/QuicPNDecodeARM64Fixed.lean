import Arm64.Trusted.ISA.Semantics

namespace Quic.PNDecode.ARM64Fixed

open Arm64

abbrev Word64 := BitVec 64

def words : List (BitVec 32) :=
  [0xf9400000, 0xf9400021, 0xf9400042, 0xd1002024, 0xf27bf49f, 0x9a9f07ea,
   0x91000442, 0xd2e80009, 0xeb09005f, 0x9a9f97eb, 0xaa0b014a, 0xd2800024,
   0x9ac12084, 0xeb04001f, 0x9a9f37eb, 0xd341fc85, 0x9ac12447, 0x9ac120e7,
   0x8b0000e7, 0xeb0400e6, 0x9a8720c6, 0x8b050048, 0xeb0800ff, 0x9a8780c6,
   0x8b0400ec, 0xcb040128, 0xeb0800ff, 0x9a86318c, 0x8b0500e8, 0xeb02011f,
   0x9a869187, 0xeb0900ff, 0x9a9f37ec, 0xaa0c016b, 0xd2800068, 0xf100017f,
   0x9a9f1100, 0xd2800048, 0xf100015f, 0x9a801100, 0xf100001f, 0x9a9f00e7,
   0xf9000067, 0xd65f03c0]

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

end Quic.PNDecode.ARM64Fixed
