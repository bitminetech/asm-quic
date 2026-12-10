import Arm64.Trusted.ISA.Semantics
import Requirements.QuicRd24

namespace Quic.Rd24.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400023, 0xf1000c7f, 0x54000143, 0x39400003, 0x39400404, 0x39400805,
   0x53103c63, 0x2a042063, 0x2a050063, 0xf9000043, 0xd2800000, 0xd65f03c0,
   0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 3) 3 false, .bCond .CC 40,
   .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0),
   .ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 1),
   .ldr .W32 .B8 false (.gpr 5) (.Offset (.gpr 0) 2),
   .bitfield .W32 .UBFM (.gpr 3) (.gpr 3) 16 15,
   .logicalShift .W32 .ORR (.gpr 3) (.gpr 3) (.gpr 4) .LSL 8,
   .logicalShift .W32 .ORR (.gpr 3) (.gpr 3) (.gpr 5) .LSL 0,
   .str .X64 (.gpr 3) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0, .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0, .ret (.gpr 30)]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := relativeAddress base (4 * i.val)
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def observe (s : State) (i : Instr) : Quic.Rd24.TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | .ldr _ .B8 _ (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 1)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none)

/-- Each event comes from the instruction actually fetched at the current PC. -/
inductive Fetched (prog : Program) : State → List Quic.Rd24.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List Quic.Rd24.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

end Quic.Rd24.ARM64
