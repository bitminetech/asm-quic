import Arm64.Trusted.ISA.Semantics
import Expected.QuicPbKeyBaseline

namespace Quic.PbKey.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400021, 0xf100103f, 0x540002c3, 0x39400003, 0x7100207f, 0x54000261,
   0x39400404, 0x7102009f, 0x54000202, 0x39400803, 0x7100487f, 0x540001a1,
   0x39400c05, 0x710200bf, 0x54000142, 0xd1001021, 0xeb05003f, 0x540000e1,
   0xf9000044, 0xd2800083, 0xf9000443, 0xf9000845, 0xd2800000, 0xd65f03c0,
   0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .addSubImm .W64 .SUBS .xzr .x1 4 false,
   .bCond .CC 88,
   .ldr .W32 .B8 false .x3 (.Offset .x0 0),
   .addSubImm .W32 .SUBS .xzr .x3 8 false,
   .bCond .NE 76,
   .ldr .W32 .B8 false .x4 (.Offset .x0 1),
   .addSubImm .W32 .SUBS .xzr .x4 128 false,
   .bCond .CS 64,
   .ldr .W32 .B8 false .x3 (.Offset .x0 2),
   .addSubImm .W32 .SUBS .xzr .x3 18 false,
   .bCond .NE 52,
   .ldr .W32 .B8 false .x5 (.Offset .x0 3),
   .addSubImm .W32 .SUBS .xzr .x5 128 false,
   .bCond .CS 40,
   .addSubImm .W64 .SUB .x1 .x1 4 false,
   .addSubShift .W64 .SUBS .xzr .x1 .x5 .LSL 0,
   .bCond .NE 28,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x3 4 0,
   .str .X64 .x3 (.Offset .x2 8),
   .str .X64 .x5 (.Offset .x2 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 2 0,
   .ret .lr]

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

end Quic.PbKey.ARM64
