import Arm64.Trusted.ISA.Semantics
import Expected.QuicExtUnderstoodBaseline

namespace Quic.ExtUnderstood.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400021, 0xf1000c3f, 0x54000261, 0x39400005, 0x710154bf, 0x54000201,
   0x39400405, 0x710074bf, 0x540001a1, 0x39400805, 0x710094bf, 0x54000148,
   0xd2800023, 0x9ac52063, 0xd2980004, 0xf2a00144, 0xf2c00504, 0xf2e00004,
   0xea04007f, 0x9a9f07e0, 0x14000002, 0xd2800000, 0xf9000040, 0xd2800000,
   0xd65f03c0]


def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .addSubImm .W64 .SUBS .xzr .x1 3 false, .bCond .NE 76,
   .ldr .W32 .B8 false .x5 (.Offset .x0 0),
   .addSubImm .W32 .SUBS .xzr .x5 85 false, .bCond .NE 64,
   .ldr .W32 .B8 false .x5 (.Offset .x0 1),
   .addSubImm .W32 .SUBS .xzr .x5 29 false, .bCond .NE 52,
   .ldr .W32 .B8 false .x5 (.Offset .x0 2),
   .addSubImm .W32 .SUBS .xzr .x5 37 false, .bCond .HI 40,
   .moveWide .W64 .MOVZ .x3 1 0, .dataProc2 .W64 .LSLV .x3 .x3 .x5,
   .moveWide .W64 .MOVZ .x4 0xc000 0, .moveWide .W64 .MOVK .x4 0xa 16,
   .moveWide .W64 .MOVK .x4 0x28 32, .moveWide .W64 .MOVK .x4 0 48,
   .logicalShift .W64 .ANDS .xzr .x3 .x4 .LSL 0,
   .condSelect .W64 .CSINC .x0 .xzr .xzr .EQ, .b 8,
   .moveWide .W64 .MOVZ .x0 0 0, .str .X64 .x0 (.Offset .x2 0),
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

end Quic.ExtUnderstood.ARM64
