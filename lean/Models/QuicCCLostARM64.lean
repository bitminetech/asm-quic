import Arm64.Trusted.ISA.Semantics
import Requirements.QuicCCLost

namespace Quic.CCLost.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400023, 0xf9446404, 0xeb04007f, 0x54000169,
   0xf9400043, 0xf9046403, 0xf9445c03, 0xd341fc63,
   0xf9046003, 0xd2812c04, 0xeb04007f, 0x54000042,
   0xd2812c03, 0xf9045c03, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0),
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0x8c8),
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .LS 44,
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 2) 0),
   .str .X64 (.gpr 3) (.Offset (.gpr 0) 0x8c8),
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x8b8),
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 1 63,
   .str .X64 (.gpr 3) (.Offset (.gpr 0) 0x8c0),
   .moveWide .W64 .MOVZ (.gpr 4) 2400 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .CS 8,
   .moveWide .W64 .MOVZ (.gpr 3) 2400 0,
   .str .X64 (.gpr 3) (.Offset (.gpr 0) 0x8b8),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := relativeAddress base (4 * i.val)
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def observe (s : State) (i : Instr) : TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none)

/-- Each event comes from the instruction actually fetched at the current PC. -/
inductive Fetched (prog : Program) : State → List TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

end Quic.CCLost.ARM64
