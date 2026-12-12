import Arm64.Trusted.ISA.Semantics
import Expected.QuicDerTakeBaseline

namespace Quic.DerTake.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xaa0303e9, 0xf9400043, 0xaa0903e2, 0xf100087f, 0x540004e3, 0x39400004,
   0x340004a4, 0x12001085, 0x71007cbf, 0x54000440, 0xf9400028, 0xeb08009f,
   0x540003e1, 0x39400405, 0xd2800046, 0x710200bf, 0x54000263, 0x710204bf,
   0x54000160, 0x710208bf, 0x540002e1, 0xf100107f, 0x540002a3, 0x39400805,
   0x34000265, 0x39400c07, 0x2a0520e5, 0xd2800086, 0x14000007, 0xf1000c7f,
   0x540001a3, 0x39400805, 0x710200bf, 0x54000143, 0xd2800066, 0x8b0500c7,
   0xeb0300ff, 0x540000c8, 0xf9000044, 0xf9000446, 0xf9000847, 0xd2800000,
   0xd65f03c0, 0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.logicalShift .W64 .ORR .x9 .xzr .x3 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .logicalShift .W64 .ORR .x2 .xzr .x9 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x3 2 false,
   .bCond .CC 156,
   .ldr .W32 .B8 false .x4 (.Offset .x0 0),
   .cbz .W32 false .x4 148,
   .logicalImm .W32 .AND .x5 .x4 0x0000001f0000001f,
   .addSubImm .W32 .SUBS .xzr .x5 31 false,
   .bCond .EQ 136,
   .ldr .W64 .X64 false .x8 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x4 .x8 .LSL 0,
   .bCond .NE 124,
   .ldr .W32 .B8 false .x5 (.Offset .x0 1),
   .moveWide .W64 .MOVZ .x6 2 0,
   .addSubImm .W32 .SUBS .xzr .x5 128 false,
   .bCond .CC 76,
   .addSubImm .W32 .SUBS .xzr .x5 129 false,
   .bCond .EQ 44,
   .addSubImm .W32 .SUBS .xzr .x5 130 false,
   .bCond .NE 92,
   .addSubImm .W64 .SUBS .xzr .x3 4 false,
   .bCond .CC 84,
   .ldr .W32 .B8 false .x5 (.Offset .x0 2),
   .cbz .W32 false .x5 76,
   .ldr .W32 .B8 false .x7 (.Offset .x0 3),
   .logicalShift .W32 .ORR .x5 .x7 .x5 .LSL 8,
   .moveWide .W64 .MOVZ .x6 4 0,
   .b 28,
   .addSubImm .W64 .SUBS .xzr .x3 3 false,
   .bCond .CC 52,
   .ldr .W32 .B8 false .x5 (.Offset .x0 2),
   .addSubImm .W32 .SUBS .xzr .x5 128 false,
   .bCond .CC 40,
   .moveWide .W64 .MOVZ .x6 3 0,
   .addSubShift .W64 .ADD .x7 .x6 .x5 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x3 .LSL 0,
   .bCond .HI 24,
   .str .X64 .x4 (.Offset .x2 0),
   .str .X64 .x6 (.Offset .x2 8),
   .str .X64 .x7 (.Offset .x2 16),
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

end Quic.DerTake.ARM64
