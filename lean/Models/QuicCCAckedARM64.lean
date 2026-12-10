import Arm64.Trusted.ISA.Semantics
import Requirements.QuicCCAcked

namespace Quic.CCAcked.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf9400803, 0xeb03003f, 0x54000349, 0xf9400042,
   0xf9400003, 0xf9400404, 0xeb04007f, 0x54000243, 0xb40002c3,
   0xd2809604, 0x9bc47c45, 0xb5000265, 0x9b047c42, 0xd2800804,
   0xd2800005, 0xd1000484, 0xd37ff8a5, 0x9ac42446, 0xeb0300df,
   0x54000083, 0x9ac42066, 0xcb060042, 0x910004a5, 0xb5ffff04,
   0xaa0503e2, 0xab020063, 0x54000082, 0xf9000003, 0xd2800000,
   0xd65f03c0, 0xd2800040, 0xd65f03c0]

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

end Quic.CCAcked.ARM64
