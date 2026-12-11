import Arm64.Trusted.ISA.Semantics
import Reference.QuicZero

namespace Quic.Zero.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf100203f, 0x54000083, 0xf800841f, 0xd1002021, 0x17fffffc,
   0xb4000081, 0x3800141f, 0xd1000421, 0x17fffffd, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0), .addSubImm .W64 .SUBS .xzr .x1 8 false,
   .bCond .CC 16, .str .X64 .xzr (.PostIndex .x0 8),
   .addSubImm .W64 .SUB .x1 .x1 8 false, .b (-16), .cbz .W64 false .x1 16,
   .str .B8 .xzr (.PostIndex .x0 1), .addSubImm .W64 .SUB .x1 .x1 1 false,
   .b (-12), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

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

end Quic.Zero.ARM64
