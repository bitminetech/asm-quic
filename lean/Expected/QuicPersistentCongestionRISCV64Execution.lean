import Expected.QuicPersistentCongestionRISCV64

noncomputable section
namespace Quic.PersistentCongestion.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CCLost (Apart AlignedExtent connectionSize relativeAddress TraceEvent)

def WriteField (off : Word) : Prop := off = 0x8b8 ∨ off = 0x8c8 ∨ off = 0x8d8
def ReadField (conn span a : Word) : Prop :=
  a = span ∨ a = conn + 0x8e8 ∨ a = conn + 0x8e0 ∨ a = conn + 0x830 ∨ a = conn + 0x8d0

structure Entry where
  initial : RAMMachine
  base : Word
  conn : Word
  span : Word
  stack : Word
  target : Word
  map : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM initial map footprint scope
  wordPlatform : StableWordRAM initial footprint
  physical : Word → Word
  pc : initial.regs.get? .PC = some base
  arg0 : initial.regs.get? .x10 = some conn
  arg1 : initial.regs.get? .x11 = some span
  sp : initial.regs.get? .x2 = some stack
  ra : initial.regs.get? .x1 = some target
  alignedStack : stack.toNat % 16 = 0
  alignedTarget : Sail.BitVec.access target 0 = 0#1
  misa : initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : initial.regs.get? .senvcfg = some 0#64
  machine : initial.regs.get? .menvcfg = some 0#64
  privilege : initial.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Word, initial.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  mode : ∃ m, (translationMode .User).run initial = .ok m initial
  stateExtent : AlignedExtent conn connectionSize
  spanExtent : AlignedExtent span 8
  codeExtent : (Quic.Baseline.Region.mk base fetchImage.length).Valid
  separateCode : Apart conn connectionSize base fetchImage.length
  separateSpan : Apart conn connectionSize span 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress base i) 0 = 0#1
  codeScope : ∀ i ∈ offsets,
    scope (relativeAddress base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress base i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ offsets, InitialFetchGranules map initial (relativeAddress base i)
    (halfword i) (halfword (i+2))
  readScope : ∀ a, ReadField conn span a → scope a 8 (.Load .Data)
  readable : ∀ a, ReadField conn span a → OrdinaryRead map initial a 8 (.Load .Data)
  unmasked : ∀ a, ReadField conn span a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run initial = .ok (.Virtaddr a) initial
  writable : ∀ off, WriteField off → OrdinaryWordWrite initial (conn + off) (physical off)
  physicalSeparate : ∀ off, WriteField off →
    ∀ i, i < 8 → ¬ footprint (physical off + BitVec.ofNat 64 i).toNat
  distinctWords : ∀ a b, WriteField a → WriteField b → a ≠ b → Apart (physical a) 8 (physical b) 8

def before (e : Entry) : RecoveryState :=
  let read (off : Word) := mappedBytes e.map (e.conn + off) 8
  ⟨read 0x8f0, read 0x8e0, read 0x8e8, read 0x830, read 0x8d0,
   read 0x8d8, read 0x8c8, read 0x8b8, read 0x8c0⟩

def spanValue (e : Entry) : Word := mappedBytes e.map e.span 8

def referenceMemory (e : Entry) :=
  if (before e).duration < (spanValue e).toNat then
    (patchWord (patchWord (patchWord e.initial (e.physical 0x8b8) 2400)
      (e.physical 0x8c8) 0) (e.physical 0x8d8) (before e).latestRTT).mem
  else e.initial.mem

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 8 | 40 | 60 => pure (pc, some (← s.regs.get? .x6, 8), none)
  | 88 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 104 => pure (pc, some ((← s.regs.get? .x6) + 24, 8), none)
  | 114 => pure (pc, none, some (← s.regs.get? .x6, 8))
  | 118 => pure (pc, none, some ((← s.regs.get? .x6) + 16, 8))
  | 122 => pure (pc, none, some ((← s.regs.get? .x6) + 32, 8))
  | _ => pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def Preserved (reg : Register) : Prop :=
  reg ≠ .PC ∧ reg ≠ .nextPC ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10

def NormalReturn (e : Entry) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some e.target ∧ t.regs.get? .x10 = some status ∧
  ∀ reg, Preserved reg → t.regs.get? reg = e.initial.regs.get? reg

def ExecutionExpected : Prop :=
  ∀ e : Entry, ∃ t trace, Fetched e.base e.initial trace t ∧ t.mem = referenceMemory e ∧
    NormalReturn e t ∧ trace.length ≤ 39

end Quic.PersistentCongestion.RISCV64
