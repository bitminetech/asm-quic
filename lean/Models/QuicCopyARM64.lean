import Arm64.Trusted.ISA.Semantics
import Reference.QuicCopy

namespace Quic.Copy.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400042, 0xf100205f, 0x540000a3, 0xf8408423, 0xf8008403, 0xd1002042, 0x17fffffb,
   0xb40000a2, 0x38401423, 0x38001403, 0xd1000442, 0x17fffffc, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x2 0), .addSubImm .W64 .SUBS .xzr .x2 8 false,
   .bCond .CC 20, .ldr .W64 .X64 false .x3 (.PostIndex .x1 8), .str .X64 .x3 (.PostIndex .x0 8),
   .addSubImm .W64 .SUB .x2 .x2 8 false, .b (-20), .cbz .W64 false .x2 20,
   .ldr .W32 .B8 false .x3 (.PostIndex .x1 1), .str .B8 .x3 (.PostIndex .x0 1),
   .addSubImm .W64 .SUB .x2 .x2 1 false, .b (-16), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def program (base : Address) : Program := Program.ofWords base words

def site (base : Address) (i : Nat) : Address := address base (4 * i)

def HasImage (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]

abbrev Event := Address × Option (Address × Nat) × Option (Address × Nat)

def observation (inst : Instr) (s : State) : Event :=
  match inst with
  | .ldr _ size _ _ mode =>
      (s.pc, some ((evalAddrMode s mode).1, size.bytes), none)
  | .str size _ mode =>
      (s.pc, none, some ((evalAddrMode s mode).1, size.bytes))
  | _ => (s.pc, none, none)

inductive Executes (base : Address) : List Event → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Event} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observation inst s :: events) s t

end Quic.Copy.ARM64
