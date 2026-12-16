import Models.RISCV64Resident
import Expected.QuicCloseTimerLinked
import Expected.QuicPTOPeriodRISCV64Equal
import Expected.QuicPTOPeriodUncappedRISCV64Equal
import Expected.QuicCloseTimerArithmetic

noncomputable section

namespace Quic.CloseTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

def bytes : List UInt8 :=
  [0x79, 0x71, 0x06, 0xe0, 0x2a, 0xe4, 0x2e, 0xe8, 0x89, 0x42, 0x16, 0xec,
   0x93, 0x0f, 0xf5, 0x7f, 0xa3, 0xbc, 0x0f, 0x0e, 0x2c, 0x08, 0x10, 0x10,
   0xef, 0xf0, 0x9f, 0xe9, 0x0d, 0xe1, 0x02, 0x73, 0xc2, 0x65, 0x83, 0xb2,
   0x05, 0x00, 0x9a, 0x92, 0x63, 0xeb, 0x62, 0x00, 0x9a, 0x92, 0x63, 0xe8,
   0x62, 0x00, 0x9a, 0x92, 0x63, 0xe5, 0x62, 0x00, 0x7d, 0x53, 0x63, 0x93,
   0x62, 0x00, 0xf9, 0x52, 0xa2, 0x65, 0x93, 0x8f, 0xf5, 0x7f, 0xa3, 0xb0,
   0x5f, 0x12, 0xfd, 0x52, 0x93, 0x8f, 0xf5, 0x7f, 0xa3, 0xb0, 0x5f, 0x10,
   0x93, 0x8f, 0xf5, 0x7f, 0xa3, 0xb4, 0x5f, 0x12, 0x01, 0x45, 0x82, 0x60,
   0x45, 0x61, 0x82, 0x80]

def offsets : List Nat :=
  [0,2,4,6,8,10,12,16,20,22,24,28,30,32,34,38,40,44,46,50,52,56,58,
   62,64,66,70,74,76,80,84,88,92,94,96,98]

def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec

def highHalf (map : LinuxMapping) (base : Word) (off : Nat) : BitVec 16 :=
  if off + 4 ≤ bytes.length then halfword (off + 2)
  else mappedBytes map (relativeAddress base (off + 2)) 2

def execute (instr : instruction) : SailM ExecutionResult :=
  let expanded := match instr with
    | .C_ADDI16SP v => some (execute_C_ADDI16SP v)
    | .C_SDSP v => some (execute_C_SDSP v.1 v.2)
    | .C_LDSP v => some (execute_C_LDSP v.1 v.2)
    | .C_ADDI4SPN v => some (execute_C_ADDI4SPN v.1 v.2)
    | .C_ADD v => some (execute_C_ADD v.1 v.2)
    | _ => none
  match expanded with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar instr
where
  executeScalar : instruction → SailM ExecutionResult
    | .STORE (imm, data, addr, 8) => execute_STORE imm data addr 8
    | .JAL (imm, dst) => execute_JAL imm dst
    | x => Quic.PTOPeriodUncapped.RISCV64.executeFull x

structure Placement where
  physical : Address → Address
  executable : Address → Prop
  readable : Address → Prop

def view (p : Placement) (s : RAMMachine) : LinuxMapping :=
  ⟨fun a => (s.mem[(p.physical a).toNat]?).getD 0, p.executable, p.readable⟩

structure Call where
  initial : RAMMachine
  base : Word
  conn : Word
  clock : Word
  stack : Word
  returnPC : Word

def frameBase (c : Call) : Word := c.stack - 48
def slot (c : Call) (i : Nat) : Word := relativeAddress (frameBase c) (8 * i)
def ptoBase (c : Call) : Word := c.base - 0x150
def continuation (c : Call) : Word := relativeAddress c.base 28

def closeOffset : Word := 2336
def lossOffset : Word := 2304
def pingOffset : Word := 2344

def maintained (reg : Register) : Prop :=
  reg ≠ .PC ∧ reg ≠ .nextPC ∧ reg ≠ .x1 ∧ reg ≠ .x2 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧
  reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧
  reg ≠ .x31

def owns (p : Placement) (loc : Word) (size index : Nat) : Prop :=
  ∃ j < size, (p.physical (relativeAddress loc j)).toNat = index

def writes (p : Placement) (c : Call) (index : Nat) : Prop :=
  (∃ i < 5, owns p (slot c i) 8 index) ∨
  ∃ off ∈ [countOffset, closeOffset, lossOffset, pingOffset], owns p (c.conn + off) 8 index

structure Frame (p : Placement) (c : Call) (s : RAMMachine) : Prop where
  regs : ∀ reg, maintained reg → s.regs.get? reg = c.initial.regs.get? reg
  ram : ∀ index, ¬ writes p c index → s.mem[index]? = c.initial.mem[index]?
  retains : RetainsRAM c.initial s

def writeLocations (c : Call) : List Word :=
  (List.range 5).map (slot c) ++ [c.conn + countOffset, c.conn + closeOffset,
    c.conn + lossOffset, c.conn + pingOffset]

def keptInputs (c : Call) : List Word :=
  [c.clock, c.conn + smoothOffset, c.conn + varianceOffset, c.conn + delayOffset]

/-- Ordinary Linux RAM grants for states whose writes and register changes stay
inside the timer ABI, including the nested PTO's result slot. -/
structure Boundary (p : Placement) (c : Call) : Prop where
  cpu : ∀ s, Frame p c s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Frame p c s → ∀ i ∈ offsets,
    InitialFetchGranules (view p c.initial) s (relativeAddress c.base i)
      (halfword i) (highHalf (view p c.initial) c.base i)
  store : ∀ s, Frame p c s → ∀ a ∈ writeLocations c, OrdinaryWordWrite s a (p.physical a)
  read : ∀ s, Frame p c s → ∀ a ∈ writeLocations c ++ keptInputs c,
    OrdinaryRead (view p s) s a 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  userMode : ∀ s, Frame p c s → ∃ mode, (translationMode .User).run s = .ok mode s

structure Entry (p : Placement) (c : Call) : Prop where
  pc : c.initial.regs.get? .PC = some c.base
  conn : c.initial.regs.get? .x10 = some c.conn
  clock : c.initial.regs.get? .x11 = some c.clock
  stack : c.initial.regs.get? .x2 = some c.stack
  link : c.initial.regs.get? .x1 = some c.returnPC
  stackAlign : c.stack.toNat % 16 = 0
  stackLow : 48 ≤ c.stack.toNat
  returnAlign : Sail.BitVec.access c.returnPC 0 = 0#1
  codeAlign : c.base.toNat % 4 = 0
  codeExtent : c.base.toNat + bytes.length ≤ 2^64
  ptoLow : 0x150 ≤ c.base.toNat
  connExtent : extent c.conn connectionSize
  clockExtent : extent c.clock 8
  contiguous : ∀ a ∈ writeLocations c, ∀ j < 8,
    p.physical (relativeAddress a j) = relativeAddress (p.physical a) j
  separateWords : ∀ a ∈ writeLocations c, ∀ b ∈ writeLocations c ++ keptInputs c, a ≠ b →
    apart (p.physical a) 8 (p.physical b) 8
  keptSeparate : ∀ a ∈ keptInputs c, ∀ i < 8, ¬ writes p c (p.physical (relativeAddress a i)).toNat
  connStack : apart c.conn connectionSize (frameBase c) 48
  connClock : apart c.conn connectionSize c.clock 8
  clockStack : apart c.clock 8 (frameBase c) 48
  ptoConn : apart (ptoBase c) Quic.PTOPeriodUncapped.RISCV64.bytes.length c.conn connectionSize
  ptoStack : apart (ptoBase c) Quic.PTOPeriodUncapped.RISCV64.bytes.length (frameBase c) 48
  platform : Boundary p c

def ptoInputs (p : Placement) (c : Call) : Quic.PTOPeriodUncapped.PublicWords :=
  let map := view p c.initial
  ⟨2, mappedBytes map (c.conn + smoothOffset) 8, mappedBytes map (c.conn + varianceOffset) 8,
    mappedBytes map (c.conn + delayOffset) 8, 0⟩

def prefixMemory (p : Placement) (c : Call) : RAMMachine :=
  let m := patchWord c.initial (p.physical (slot c 0)) c.returnPC
  let m := patchWord m (p.physical (slot c 1)) c.conn
  let m := patchWord m (p.physical (slot c 2)) c.clock
  let m := patchWord m (p.physical (slot c 3)) 2
  patchWord m (p.physical (c.conn + countOffset)) 0

def observe (base : Word) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 2 => return (pc, none, some (← s.regs.get? .x2, 8))
  | 4 => return (pc, none, some ((← s.regs.get? .x2) + 8, 8))
  | 6 => return (pc, none, some ((← s.regs.get? .x2) + 16, 8))
  | 10 => return (pc, none, some ((← s.regs.get? .x2) + 24, 8))
  | 16 => return (pc, none, some ((← s.regs.get? .x31) + 249, 8))
  | 30 => return (pc, some ((← s.regs.get? .x2) + 32, 8), none)
  | 32 => return (pc, some ((← s.regs.get? .x2) + 16, 8), none)
  | 34 => return (pc, some (← s.regs.get? .x11, 8), none)
  | 64 => return (pc, some ((← s.regs.get? .x2) + 8, 8), none)
  | 70 => return (pc, none, some ((← s.regs.get? .x31) + 289, 8))
  | 80 => return (pc, none, some ((← s.regs.get? .x31) + 257, 8))
  | 88 => return (pc, none, some ((← s.regs.get? .x31) + 297, 8))
  | 94 => return (pc, some (← s.regs.get? .x2, 8), none)
  | _ => return (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : Event} {trace : List Event}
      (observation : observe base s = some head)
      (step : (retireFetched execute).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def prefixTrace (c : Call) : List Event :=
  let pc := relativeAddress c.base
  [(pc 0, none, none), (pc 2, none, some (slot c 0, 8)), (pc 4, none, some (slot c 1, 8)),
   (pc 6, none, some (slot c 2, 8)), (pc 8, none, none), (pc 10, none, some (slot c 3, 8)),
   (pc 12, none, none), (pc 16, none, some (c.conn + countOffset, 8)), (pc 20, none, none),
   (pc 22, none, none), (pc 24, none, none)]

def PrefixExpected : Prop :=
  ∀ p c, Entry p c →
    ∃ t, Fetched c.base c.initial (prefixTrace c) t ∧ t.mem = (prefixMemory p c).mem ∧
      Frame p c t ∧ t.regs.get? .PC = some (ptoBase c) ∧ t.regs.get? .x1 = some (continuation c) ∧
      t.regs.get? .x2 = some (frameBase c) ∧ t.regs.get? .x10 = some c.conn ∧
      t.regs.get? .x11 = some (slot c 3) ∧ t.regs.get? .x12 = some (slot c 4)

end Quic.CloseTimer.RISCV64
