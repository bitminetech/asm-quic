import Arm64.Trusted.ISA.Semantics
import Expected.QuicDerIntPutBaseline

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xd2800403, 0x39400004, 0xf100047f, 0x540000a0, 0x35000084, 0x91000400, 0xd1000463, 0x17fffffa, 0x52800045, 0x39000025, 0xaa0303e5, 0x7102009f, 0x540000c3, 0x3900083f, 0x910004a5, 0x39000425, 0x91000c21, 0x14000003, 0x39000425, 0x91000821, 0x910008a5, 0xf9000045, 0x39400004, 0x39000024, 0x91000400, 0x91000421, 0xd1000463, 0xb5ffff63, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ .x3 32 0, .ldr .W32 .B8 false .x4 (.Offset .x0 0),
   .addSubImm .W64 .SUBS .xzr .x3 1 false, .bCond .EQ 20,
   .cbz .W32 true .x4 16, .addSubImm .W64 .ADD .x0 .x0 1 false,
   .addSubImm .W64 .SUB .x3 .x3 1 false, .b (-24),
   .moveWide .W32 .MOVZ .x5 2 0, .str .B8 .x5 (.Offset .x1 0),
   .logicalShift .W64 .ORR .x5 .xzr .x3 .LSL 0, .addSubImm .W32 .SUBS .xzr .x4 128 false,
   .bCond .CC 24, .str .B8 .xzr (.Offset .x1 2),
   .addSubImm .W64 .ADD .x5 .x5 1 false, .str .B8 .x5 (.Offset .x1 1),
   .addSubImm .W64 .ADD .x1 .x1 3 false, .b 12,
   .str .B8 .x5 (.Offset .x1 1), .addSubImm .W64 .ADD .x1 .x1 2 false,
   .addSubImm .W64 .ADD .x5 .x5 2 false, .str .X64 .x5 (.Offset .x2 0),
   .ldr .W32 .B8 false .x4 (.Offset .x0 0), .str .B8 .x4 (.Offset .x1 0),
   .addSubImm .W64 .ADD .x0 .x0 1 false, .addSubImm .W64 .ADD .x1 .x1 1 false,
   .addSubImm .W64 .SUB .x3 .x3 1 false, .cbz .W64 true .x3 (-20),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4 * i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, none, none⟩

inductive Executes (base : Address) : List Access → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observe inst s :: events) s t

def one (base : Address) (i : Fin words.length) (s : State) : State :=
  (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s

end Quic.DerIntPut.ARM64
