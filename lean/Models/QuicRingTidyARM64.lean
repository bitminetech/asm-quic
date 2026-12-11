import Arm64.Trusted.ISA.Semantics

namespace Quic.RingTidy.ARM64

open Arm64

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf9400002, 0xf9400403, 0xf9400804, 0xb4000164, 0xd379e065, 0x8b050025,
   0xf94008a5, 0xf26800a5, 0x540000c1, 0xd1000484, 0x91000463, 0xeb02007f,
   0x9a8303e3, 0x17fffff6, 0xf9000403, 0xf9000804, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0),
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 8),
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 16),
   .cbz .W64 false (.gpr 4) 44,
   .bitfield .W64 .UBFM (.gpr 5) (.gpr 3) 57 56,
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 1) (.gpr 5) .LSL 0,
   .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 5) 16),
   .logicalImm .W64 .ANDS (.gpr 5) (.gpr 5) 0x1000000,
   .bCond .NE 24,
   .addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 2) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 3) .xzr (.gpr 3) .EQ,
   .b (-40),
   .str .X64 (.gpr 3) (.Offset (.gpr 0) 8),
   .str .X64 (.gpr 4) (.Offset (.gpr 0) 16),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def observe (s : State) (inst : Instr) : TraceEvent :=
  (s.pc,
   match inst with
   | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr src) offset) =>
       some (s.readReg64 (.gpr src) + offset, 8)
   | _ => none,
   match inst with
   | .str .X64 (.gpr _) (.Offset (.gpr dst) offset) =>
       some (s.readReg64 (.gpr dst) + offset, 8)
   | _ => none)

inductive Fetched (prog : Program) : List TraceEvent → State → State → Prop where
  | done (s : State) : Fetched prog [] s s
  | next {tail : List TraceEvent} {s t u : State} {i : Instr}
      (running : s.status = .Running) (decode : prog.fetchMem s.mem s.pc = some i)
      (exec : prog.evalInst i s = t) (remaining : Fetched prog tail t u) :
      Fetched prog (observe s i :: tail) s u

end Quic.RingTidy.ARM64
