import Arm64.Trusted.ISA.Semantics
import Requirements.QuicRTTSample

namespace Quic.RTTSample.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf9046801, 0xf9447809, 0xb100053f, 0x54000101,
   0xf9400069, 0xf9047809, 0xf9046c01, 0xf9047001, 0xd341fc29,
   0xf9047409, 0x14000022, 0xf9446c09, 0xeb09003f, 0x9a893029,
   0xf9046c09, 0xf9400042, 0xf940240a, 0xf27d015f, 0x54000080,
   0xf944180a, 0xeb0a005f, 0x9a8a3042, 0xcb09002a, 0xeb02015f,
   0x54000043, 0xcb020021, 0xf944700c, 0xeb01018d, 0xda8d25ad,
   0xf944740e, 0xcb4e09cf, 0x8b4d09ef, 0x924005ce, 0x924005ad,
   0xeb0e01bf, 0xda1f01ef, 0xf904740f, 0xcb4c0d8f, 0x8b410def,
   0x9240098c, 0x92400821, 0xeb0c003f, 0xda1f01ef, 0xf904700f,
   0xd2800000, 0xd65f03c0]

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

end Quic.RTTSample.ARM64
