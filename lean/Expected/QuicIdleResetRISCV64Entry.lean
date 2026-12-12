import Expected.QuicIdleResetRISCV64Fetch
import Reference.QuicIdleReset

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (apart extent connectionSize Event smoothOffset varianceOffset delayOffset countOffset)

structure Invocation where
  initial : RAMMachine
  base : Word
  conn : Word
  clock : Word
  keep : Word
  stack : Word
  returnPC : Word
  physical : Word → Word
  mapping : LinuxMapping
  footprint : Nat → Prop

def liveMap (c : Invocation) (s : RAMMachine) : LinuxMapping :=
  {c.mapping with byteAt := fun a => (s.mem[(c.physical a).toNat]?).getD 0}

def frameBase (c : Invocation) : Word := c.stack - 64
def slot (c : Invocation) (n : Nat) : Word := address (frameBase c) (8 * n)
def ptoBase (c : Invocation) : Word := c.base - 720
def continuation (c : Invocation) : Word := address c.base 120

def idleOffset : Word := 0x908
def localOffset : Word := 0x910
def peerOffset : Word := 0x7f8
def pingOffset : Word := 0x928

def preserved (reg : Register) : Prop := ¬ScratchRegister reg ∧ reg ≠ .x1 ∧ reg ≠ .x2

def writeLocations (c : Invocation) : List Word :=
  (List.range 7).map (slot c) ++ [c.conn + idleOffset, c.conn + pingOffset]

def inputsLocations (c : Invocation) : List Word :=
  [c.clock,c.keep,c.conn + localOffset,c.conn + peerOffset,c.conn + smoothOffset,
    c.conn + varianceOffset,c.conn + delayOffset,c.conn + countOffset]

def owned (c : Invocation) (i : Nat) : Prop :=
  ∃ a ∈ writeLocations c, ∃ j < 8, (address (c.physical a) j).toNat = i

def Frame (c : Invocation) (s : RAMMachine) : Prop :=
  (∀ reg, preserved reg → s.regs.get? reg = c.initial.regs.get? reg) ∧
  (∀ i, ¬owned c i → s.mem[i]? = c.initial.mem[i]?) ∧
  (∀ i, c.footprint i → s.mem[i]? = c.initial.mem[i]?)

def WordUnchanged (c : Invocation) (s : RAMMachine) (a : Word) : Prop :=
  ∀ j < 8, s.mem[(c.physical (address a j)).toNat]? = c.initial.mem[(c.physical (address a j)).toNat]?

structure DataRead (c : Invocation) (s : RAMMachine) (a : Word) : Prop where
  aligned : a.toNat % 8 = 0
  user : s.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Word, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ mode, (translationMode .User).run s = .ok mode s
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  ordinary : OrdinaryRead (liveMap c s) s a 8 (.Load .Data)

structure Entry (c : Invocation) : Prop where
  pc : c.initial.regs.get? .PC = some c.base
  conn : c.initial.regs.get? .x10 = some c.conn
  clock : c.initial.regs.get? .x11 = some c.clock
  keep : c.initial.regs.get? .x12 = some c.keep
  stack : c.initial.regs.get? .x2 = some c.stack
  returnPC : c.initial.regs.get? .x1 = some c.returnPC
  codeAlign : c.base.toNat % 4 = 0
  codeExtent : c.base.toNat + 308 ≤ 2^64
  stackLow : 64 ≤ c.stack.toNat
  stackAlign : c.stack.toNat % 16 = 0
  returnAlign : Sail.BitVec.access c.returnPC 0 = 0#1
  inputRead : ∀ s, Frame c s → ∀ a ∈ inputsLocations c, WordUnchanged c s a → DataRead c s a
  localRead : ∀ s, Frame c s → ∀ n < 7, DataRead c s (slot c n)
  store : ∀ s, Frame c s → ∀ a ∈ writeLocations c, OrdinaryWordWrite s a (c.physical a)
  inputSeparation : ∀ a ∈ inputsLocations c, ∀ i < 8, ¬owned c (c.physical (address a i)).toNat
  physicalWrite : ∀ a ∈ writeLocations c, ∀ j < 8,
    c.physical (address a j) = address (c.physical a) j
  writableUnprotected : ∀ a ∈ writeLocations c, ∀ j < 8, ¬c.footprint (address (c.physical a) j).toNat
  distinctLocal : ∀ a ∈ writeLocations c, ∀ b ∈ writeLocations c, a ≠ b →
    apart (c.physical a) 8 (c.physical b) 8
  cpu : ∀ s, Frame c s → (currentlyEnabled .Ext_Zca).run s = .ok true s ∧ DecodeFeatures s
  fetch : ∀ s, Frame c s → ∀ j row, words[j]? = some row →
    InitialFetchGranules c.mapping s (address c.base (4 * j)) (lowHalf row.1) (highHalf row.1)

def inputs (c : Invocation) : Inputs :=
  let word (a : Word) := mappedBytes (liveMap c c.initial) a 8
  ⟨word (c.conn + localOffset), word (c.conn + peerOffset), word c.clock, word c.keep,
    word (c.conn + smoothOffset), word (c.conn + varianceOffset),
    word (c.conn + delayOffset), word (c.conn + countOffset)⟩

def firstWords (c : Invocation) : List (Word × Word) :=
  [(slot c 0,c.returnPC), (slot c 1,c.conn), (slot c 2,c.clock), (slot c 3,c.keep)]

def spilled (c : Invocation) : RAMMachine :=
  (firstWords c).foldl (fun s (a,v) => patchWord s (c.physical a) v) c.initial

def enterTrace (c : Invocation) : List Event :=
  (c.base, none, none) :: ((List.range 4).map fun i => (address c.base (4 * (i+1)), none, some (slot c i,8)))

def EnterExpected : Prop :=
  ∀ c, Entry c →
    ∃ s, Fetched c.initial (enterTrace c) s ∧ Frame c s ∧ s.mem = (spilled c).mem ∧
      s.regs.get? .PC = some (address c.base 20) ∧
      s.regs.get? .x2 = some (frameBase c) ∧ s.regs.get? .x10 = some c.conn

end Quic.IdleReset.RISCV64
