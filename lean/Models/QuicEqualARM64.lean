import Arm64.Trusted.ISA.Semantics
import Reference.QuicEqual

namespace Quic.Equal.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400042, 0xd2800004, 0xb40000e2, 0x38401405, 0x38401426, 0x4a0600a5,
   0xaa050084, 0xd1000442, 0x17fffffa, 0xf100009f, 0x9a9f17e4, 0xf9000064,
   0xd2800004, 0xd2800005, 0xd2800006, 0xf1000040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x4 0 0,
   .cbz .W64 false .x2 28,
   .ldr .W32 .B8 false .x5 (.PostIndex .x0 1),
   .ldr .W32 .B8 false (.gpr 6) (.PostIndex .x1 1),
   .logicalShift .W32 .EOR .x5 .x5 (.gpr 6) .LSL 0,
   .logicalShift .W64 .ORR .x4 .x4 .x5 .LSL 0,
   .addSubImm .W64 .SUB .x2 .x2 1 false,
   .b (-24),
   .addSubImm .W64 .SUBS .xzr .x4 0 false,
   .condSelect .W64 .CSINC .x4 .xzr .xzr .NE,
   .str .X64 .x4 (.Offset .x3 0),
   .moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVZ (.gpr 6) 0 0,
   .addSubImm .W64 .SUBS .x0 .x2 0 false,
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words

def site (base : Address) (index : Nat) : Address := address base (4 * index)

def HasImage (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]

abbrev Event := Address × Option (Address × Nat) × Option (Address × Nat)

def observation (inst : Instr) (s : State) : Event :=
  match inst with
  | .ldr _ size _ _ mode => (s.pc, some ((evalAddrMode s mode).1, size.bytes), none)
  | .str size _ mode => (s.pc, none, some ((evalAddrMode s mode).1, size.bytes))
  | _ => (s.pc, none, none)

inductive Executes (base : Address) : List Event → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Event} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observation inst s :: events) s t

end Quic.Equal.ARM64
