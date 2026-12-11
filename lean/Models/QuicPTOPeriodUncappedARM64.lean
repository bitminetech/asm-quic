import Arm64.Trusted.ISA.Semantics
import Requirements.QuicPTOPeriodUncapped

namespace Quic.PTOPeriodUncapped.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf100083f, 0x54000368, 0xf9447403, 0xd37efc64, 0xb5000304,
   0xd37ef463, 0xd2807d04, 0xeb04007f, 0x9a842063, 0xf9447004, 0xab040063,
   0x54000222, 0xf100083f, 0x54000081, 0xf9441804, 0xab040063, 0x54000182,
   0xf9447c04, 0xd2800805, 0xeb05009f, 0x54000102, 0x9ac42065, 0x9ac424a6,
   0xeb0300df, 0x54000081, 0xf9000045, 0xd2800000, 0xd65f03c0, 0xd2800040,
   0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := base + BitVec.ofNat 64 (4 * i.val)
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def observe (s : State) (i : Instr) : Event :=
  (s.pc,
    match i with
    | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none)

/-- Each event comes from the instruction actually fetched at the current PC. -/
inductive Fetched (prog : Program) : State → List Event → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

def addr (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

def ptr (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

def args (s : State) : Arguments := ⟨ptr s 0, ptr s 1, ptr s 2⟩

def inputs (s : State) : PublicWords := readInputs s.mem.read64 (args s)

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  alignedStack : s.sp.toNat % 16 = 0
  alignedReturn : (ptr s 30).toNat % 4 = 0
  connExtent : extent (ptr s 0) connectionSize
  spaceExtent : extent (ptr s 1) 8
  outputExtent : extent (ptr s 2) 8
  connSpace : apart (ptr s 0) connectionSize (ptr s 1) 8
  connOutput : apart (ptr s 0) connectionSize (ptr s 2) 8
  spaceOutput : apart (ptr s 1) 8 (ptr s 2) 8
  codeOutput : apart base (4 * words.length) (ptr s 2) 8
  readSpace : s.mem.canRead (ptr s 1) 8 = true
  readVariance : s.mem.canRead (ptr s 0 + varianceOffset) 8 = true
  readSmooth : s.mem.canRead (ptr s 0 + smoothOffset) 8 = true
  readDelay : s.mem.canRead (ptr s 0 + delayOffset) 8 = true
  readCount : s.mem.canRead (ptr s 0 + countOffset) 8 = true
  writeOutput : s.mem.canWrite (ptr s 2) 8 = true

def referenceMemory (s : State) : Memory :=
  match (result (inputs s)).2 with
  | some v => s.mem.write64 (ptr s 2) v
  | none => s.mem

def ambient (s : State) : State :=
  {s with pc := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def NormalReturn (s t : State) : Prop :=
  t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (result (inputs s)).1 ∧
    (∀ r : BitVec 5, 7 ≤ r.toNat → ptr t r = ptr s r) ∧ ambient t = ambient s

end Quic.PTOPeriodUncapped.ARM64
