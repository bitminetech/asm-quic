import Arm64.Trusted.ISA.Semantics
import Expected.QuicDerIntGetBaseline

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400829, 0xf100213f, 0x54000783, 0xf9400c29, 0xf100813f, 0x54000723, 0xf9400428, 0xf9400029,
   0xeb09011f, 0x54000648, 0xcb080129, 0xf1000d3f, 0x540005e3, 0x8b080000, 0x3940000a, 0xf100095f,
   0x54000561, 0x3940040a, 0xb400052a, 0xf100855f, 0x540004e8, 0xd1000929, 0xeb09015f, 0x54000488,
   0x91000800, 0x3940000b, 0xf102017f, 0x54000402, 0xb50000eb, 0xf100055f, 0x540003a0, 0x3940040b,
   0xf102017f, 0x54000343, 0x14000003, 0xf100815f, 0x540002e8, 0x8b0a0108, 0x91000908, 0xf9000048,
   0xf100855f, 0x54000061, 0x91000400, 0xd100054a, 0xd2800409, 0xcb0a0129, 0xb40000a9, 0x3900007f,
   0x91000463, 0xd1000529, 0xb5ffffa9, 0x3940000b, 0x3900006b, 0x91000400, 0x91000463, 0xd100054a,
   0xb5ffff6a, 0xd2800000, 0xd65f03c0, 0xf900005f, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x1 16), .addSubImm .W64 .SUBS .xzr .x9 8 false,
   .bCond .CC 240, .ldr .W64 .X64 false .x9 (.Offset .x1 24),
   .addSubImm .W64 .SUBS .xzr .x9 32 false, .bCond .CC 228,
   .ldr .W64 .X64 false .x8 (.Offset .x1 8), .ldr .W64 .X64 false .x9 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x8 .x9 .LSL 0, .bCond .HI 200,
   .addSubShift .W64 .SUB .x9 .x9 .x8 .LSL 0, .addSubImm .W64 .SUBS .xzr .x9 3 false,
   .bCond .CC 188, .addSubShift .W64 .ADD .x0 .x0 .x8 .LSL 0,
   .ldr .W32 .B8 false .x10 (.Offset .x0 0), .addSubImm .W64 .SUBS .xzr .x10 2 false,
   .bCond .NE 172, .ldr .W32 .B8 false .x10 (.Offset .x0 1),
   .cbz .W64 false .x10 164, .addSubImm .W64 .SUBS .xzr .x10 33 false,
   .bCond .HI 156, .addSubImm .W64 .SUB .x9 .x9 2 false,
   .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0, .bCond .HI 144,
   .addSubImm .W64 .ADD .x0 .x0 2 false, .ldr .W32 .B8 false .x11 (.Offset .x0 0),
   .addSubImm .W64 .SUBS .xzr .x11 128 false, .bCond .CS 128,
   .cbz .W64 true .x11 28, .addSubImm .W64 .SUBS .xzr .x10 1 false,
   .bCond .EQ 116, .ldr .W32 .B8 false .x11 (.Offset .x0 1),
   .addSubImm .W64 .SUBS .xzr .x11 128 false, .bCond .CC 104,
   .b 12, .addSubImm .W64 .SUBS .xzr .x10 32 false,
   .bCond .HI 92, .addSubShift .W64 .ADD .x8 .x8 .x10 .LSL 0,
   .addSubImm .W64 .ADD .x8 .x8 2 false, .str .X64 .x8 (.Offset .x2 0),
   .addSubImm .W64 .SUBS .xzr .x10 33 false, .bCond .NE 12,
   .addSubImm .W64 .ADD .x0 .x0 1 false, .addSubImm .W64 .SUB .x10 .x10 1 false,
   .moveWide .W64 .MOVZ .x9 32 0, .addSubShift .W64 .SUB .x9 .x9 .x10 .LSL 0,
   .cbz .W64 false .x9 20, .str .B8 .xzr (.Offset .x3 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false, .addSubImm .W64 .SUB .x9 .x9 1 false,
   .cbz .W64 true .x9 (-12), .ldr .W32 .B8 false .x11 (.Offset .x0 0),
   .str .B8 .x11 (.Offset .x3 0), .addSubImm .W64 .ADD .x0 .x0 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false, .addSubImm .W64 .SUB .x10 .x10 1 false,
   .cbz .W64 true .x10 (-20), .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr, .str .X64 .xzr (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0, .ret .lr]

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

end Quic.DerIntGet.ARM64
