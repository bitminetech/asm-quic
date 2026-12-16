import Models.RISCV64Resident
import Expected.QuicConnDrainContract
import Expected.QuicCloseTimerRISCV64Baseline

noncomputable section

namespace Quic.ConnDrain.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (Placement view Call LeafRAM owns)

def bytes : List UInt8 :=
  [0x83, 0x32, 0x85, 0x00, 0x13, 0x03, 0x40, 0x00, 0x63, 0xf8, 0x62, 0x02,
   0x13, 0x03, 0x30, 0x00, 0x63, 0x86, 0x62, 0x00, 0x83, 0x32, 0x06, 0x00,
   0x23, 0x38, 0x55, 0x04, 0x93, 0x02, 0x40, 0x00, 0x23, 0x34, 0x55, 0x00,
   0x83, 0x32, 0x85, 0x04, 0x93, 0xe2, 0x42, 0x00, 0x93, 0xf2, 0xf2, 0xdf,
   0x23, 0x34, 0x55, 0x04, 0x6f, 0x00, 0xc0, 0x03, 0x13, 0x05, 0x00, 0x00,
   0x67, 0x80, 0x00, 0x00]

def offsets : List Nat := [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60]
def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec

def timerDistance : Word := 112

structure EntryCall where
  timer : Call
  error : Word

def EntryCall.base (c : EntryCall) : Word := c.timer.base - timerDistance

def writeLocations (c : EntryCall) : List Word :=
  [c.timer.conn + stateOffset, c.timer.conn + flagsOffset, c.timer.conn + errorOffset]

def readLocations (c : EntryCall) : List Word :=
  [c.timer.conn + stateOffset, c.timer.conn + flagsOffset, c.error]

def clobbered (reg : Register) : Prop :=
  reg = .PC ∨ reg = .nextPC ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x10

structure FrontFrame (p : Placement) (c : EntryCall) (s : RAMMachine) : Prop where
  regs : ∀ reg, ¬ clobbered reg → s.regs.get? reg = c.timer.initial.regs.get? reg
  ram : ∀ index, (∀ a ∈ writeLocations c, ¬ owns p a 8 index) → s.mem[index]? = c.timer.initial.mem[index]?
  retains : RetainsRAM c.timer.initial s

structure stateFrame (p : Placement) (c : EntryCall) (s : RAMMachine) : Prop where
  regs : ∀ reg, Quic.CloseTimer.RISCV64.maintained reg → s.regs.get? reg = c.timer.initial.regs.get? reg
  ram : ∀ index, (∀ a ∈ writeLocations c, ¬ owns p a 8 index) →
    ¬ Quic.CloseTimer.RISCV64.writes p c.timer index → s.mem[index]? = c.timer.initial.mem[index]?
  retains : RetainsRAM c.timer.initial s

def lifecycle (p : Placement) (c : EntryCall) : Word :=
  mappedBytes (view p c.timer.initial) (c.timer.conn + stateOffset) 8

def flags (p : Placement) (c : EntryCall) : Word :=
  mappedBytes (view p c.timer.initial) (c.timer.conn + flagsOffset) 8

def prefixStores (p : Placement) (c : EntryCall) : List (Word × Word) :=
  (if lifecycle p c = 3 then [] else [(c.timer.conn + errorOffset,
    mappedBytes (view p c.timer.initial) c.error 8)]) ++
  [(c.timer.conn + stateOffset, 4), (c.timer.conn + flagsOffset, (flags p c ||| 4) &&& ~~~512)]

def prefixMemory (p : Placement) (c : EntryCall) : RAMMachine :=
  (prefixStores p c).foldl (fun s (a, v) => patchWord s (p.physical a) v) c.timer.initial

structure Boundary (p : Placement) (c : EntryCall) : Prop where
  cpu : ∀ s, FrontFrame p c s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, FrontFrame p c s → ∀ i ∈ offsets,
    InitialFetchGranules (view p c.timer.initial) s (relativeAddress c.base i)
      (halfword i) (halfword (i + 2))
  store : ∀ s, FrontFrame p c s → ∀ a ∈ writeLocations c, OrdinaryWordWrite s a (p.physical a)
  read : ∀ s, FrontFrame p c s → ∀ a ∈ readLocations c,
    OrdinaryRead (view p s) s a 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  userMode : ∀ s, FrontFrame p c s → ∃ mode, (translationMode .User).run s = .ok mode s

structure Entry (p : Placement) (c : EntryCall) : Prop where
  pc : c.timer.initial.regs.get? .PC = some c.base
  conn : c.timer.initial.regs.get? .x10 = some c.timer.conn
  clock : c.timer.initial.regs.get? .x11 = some c.timer.clock
  error : c.timer.initial.regs.get? .x12 = some c.error
  stack : c.timer.initial.regs.get? .x2 = some c.timer.stack
  link : c.timer.initial.regs.get? .x1 = some c.timer.returnPC
  returnAlign : Sail.BitVec.access c.timer.returnPC 0 = 0#1
  codeAlign : c.base.toNat % 4 = 0
  fit : c.base.toNat + bytes.length ≤ 2^64
  connAlign : c.timer.conn.toNat % 8 = 0
  clockAlign : c.timer.clock.toNat % 8 = 0
  errorAlign : c.error.toNat % 8 = 0
  errorExtent : extent c.error 8
  connExtent : extent c.timer.conn connectionSize
  clockExtent : extent c.timer.clock 8
  contiguous : ∀ a ∈ writeLocations c, ∀ j < 8,
    p.physical (relativeAddress a j) = relativeAddress (p.physical a) j
  readSeparate : ∀ a ∈ readLocations c, ∀ b ∈ writeLocations c, a ≠ b →
      ∀ i < 8, ¬ owns p b 8 (p.physical (relativeAddress a i)).toNat
  timerSeparate : ∀ a ∈ c.timer.clock :: (Quic.CloseTimer.RISCV64.keptInputs c.timer) ++
      Quic.CloseTimer.RISCV64.writeLocations c.timer,
    ∀ i < 8, ∀ b ∈ writeLocations c, ¬ owns p b 8 (p.physical (relativeAddress a i)).toNat
  platform : Boundary p c

def observe (base : Word) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => return (pc, some ((← s.regs.get? .x10) + stateOffset, 8), none)
  | 20 => return (pc, some (← s.regs.get? .x12, 8), none)
  | 24 => return (pc, none, some ((← s.regs.get? .x10) + errorOffset, 8))
  | 32 => return (pc, none, some ((← s.regs.get? .x10) + stateOffset, 8))
  | 36 => return (pc, some ((← s.regs.get? .x10) + flagsOffset, 8), none)
  | 48 => return (pc, none, some ((← s.regs.get? .x10) + flagsOffset, 8))
  | _ => return (pc, none, none)

def execute : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, rd, .ORI) => execute_ITYPE imm rs rd .ORI
  | .ITYPE (imm, rs, rd, .ANDI) => execute_ITYPE imm rs rd .ANDI
  | .JALR (imm, rs, rd) => execute_JALR imm rs rd
  | inst => Quic.CloseTimer.RISCV64.execute inst

inductive Fetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : Event} {trace : List Event}
      (observation : observe base s = some head)
      (step : (retireFetched Quic.ConnDrain.RISCV64.execute).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def plain (base : Word) (off : Nat) : Event := (relativeAddress base off, none, none)

def frontTrace (p : Placement) (c : EntryCall) : List Event :=
  let pc := relativeAddress c.base
  [(pc 0, some (c.timer.conn + stateOffset, 8), none), plain c.base 4, plain c.base 8] ++
  if 4 ≤ (lifecycle p c).toNat then [plain c.base 56, plain c.base 60]
  else [plain c.base 12, plain c.base 16] ++
    (if lifecycle p c = 3 then [] else
      [(pc 20, some (c.error, 8), none), (pc 24, none, some (c.timer.conn + errorOffset, 8))]) ++
    [plain c.base 28, (pc 32, none, some (c.timer.conn + stateOffset, 8)),
     (pc 36, some (c.timer.conn + flagsOffset, 8), none), plain c.base 40, plain c.base 44,
     (pc 48, none, some (c.timer.conn + flagsOffset, 8)), plain c.base 52]

def PrefixExpected : Prop :=
  ∀ p c, Entry p c →
    ∃ t, Fetched c.base c.timer.initial (frontTrace p c) t ∧ FrontFrame p c t ∧
      if 4 ≤ (lifecycle p c).toNat then
        t.regs.get? .PC = some c.timer.returnPC ∧ t.regs.get? .x10 = some 0 ∧ t.mem = c.timer.initial.mem
      else
        t.regs.get? .PC = some c.timer.base ∧ t.regs.get? .x10 = some c.timer.conn ∧
        t.mem = (prefixMemory p c).mem

end Quic.ConnDrain.RISCV64
