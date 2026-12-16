import Models.RISCV64Resident
import Expected.QuicRangeInsertRISCV64Scalar
import Expected.QuicRangeInsertRISCV64Write
import Expected.QuicRangeInsertContract

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def mapping (physical : Address → Address) (s : RAMMachine) : LinuxMapping :=
  ⟨fun addr => (s.mem[(physical addr).toNat]?).getD 0, fun _ => True, fun _ => True⟩

def SpaceWord (space address : Address) : Prop :=
  address = space + 72 ∨
    ∃ (slot : Nat) (half : Address), slot < 12 ∧ (half = 0 ∨ half = 8) ∧
      address = space + 80 + BitVec.ofNat 64 (16 * slot) + half

structure RunContext where
  initial : RAMMachine
  base : Address
  space : Address
  indexPtr : Address
  pnPtr : Address
  physical : Address → Address
  footprint : Nat → Prop

def RunContext.map (c : RunContext) (s : RAMMachine) : LinuxMapping := mapping c.physical s

def RunContext.addr (c : RunContext) (offset : Nat) : Address := c.base + BitVec.ofNat 64 offset

structure Platform (c : RunContext) : Prop where
  baseAligned : Sail.BitVec.access c.base 0 = 0#1
  spaceAligned : c.space.toNat % 8 = 0
  indexAligned : c.indexPtr.toNat % 8 = 0
  pnAligned : c.pnPtr.toNat % 8 = 0
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  status : ∃ value, c.initial.regs.get? .mstatus = some value ∧ _get_Mstatus_MPRV value = 0#1
  privilege : c.initial.regs.get? .cur_privilege = some .User
  translation : ∀ s, ResidentFrame c.footprint c.initial s →
    ∃ mode, (translationMode .User).run s = .ok mode s
  fetch : ∀ s offset, ResidentFrame c.footprint c.initial s → offset ∈ sites →
    InitialFetchGranules (c.map s) s (c.addr offset) (halfword offset) (halfword (offset + 2))
  read : ∀ s addr, ResidentFrame c.footprint c.initial s → (addr = c.indexPtr ∨ addr = c.pnPtr ∨ SpaceWord c.space addr) →
    ((transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s) ∧
      OrdinaryRead (c.map s) s addr 8 (.Load .Data)
  write : ∀ s addr, ResidentFrame c.footprint c.initial s → SpaceWord c.space addr →
    OrdinaryWordWrite s addr (c.physical addr)
  separated : ∀ addr, SpaceWord c.space addr → ∀ k : Nat, k < 8 →
    ¬ c.footprint ((c.physical addr) + BitVec.ofNat 64 k).toNat

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n+1 => do
      let yes ← retire
      if yes then retireSteps n else pure false

def slotAddr (space : Address) (slot : Nat) : Address :=
  space + 80 + BitVec.ofNat 64 (16 * slot)

def wordAt (c : RunContext) (s : RAMMachine) (addr : Address) : Address := mappedBytes (c.map s) addr 8

def copyState (c : RunContext) (s : RAMMachine) (cursor : Nat) : RAMMachine :=
  let dst := slotAddr c.space cursor
  patchWord (patchWord s (c.physical dst) (wordAt c s (dst-16)))
    (c.physical (dst+8)) (wordAt c s (dst-8))

structure LoopHead (c : RunContext) (p : ScalarInputs) (s : RAMMachine) (cursor : Nat) : Prop where
  pc : s.regs.get? .PC = some (c.addr 32)
  live : ResidentFrame c.footprint c.initial s
  regs : ScalarRegisters p s
  linkAligned : Sail.BitVec.access p.link 0 = 0#1
  space : p.space = c.space
  cursor : p.cursor = BitVec.ofNat 64 cursor
  first : p.first = c.space+80

inductive Access where
  | read (addr : Address)
  | write (addr : Address)
  deriving DecidableEq

structure Event where
  pc : Address
  data : Option Access
  deriving DecidableEq

def event (c : RunContext) (off : Nat) (data : Option Access := none) : Event :=
  ⟨c.addr off, data⟩

def observe (c : RunContext) (s : RAMMachine) (off : Nat) : Event :=
  event c off (match off with
    | 0 => (s.regs.get? .x10).map fun a => .read (a+72)
    | 2 => (s.regs.get? .x11).map .read
    | 24 => (s.regs.get? .x12).map .read
    | 42 => (s.regs.get? .x16).map fun a => .read (a-16)
    | 46 => (s.regs.get? .x16).map fun a => .read (a-8)
    | 50 | 68 => (s.regs.get? .x16).map .write
    | 54 | 72 => (s.regs.get? .x16).map fun a => .write (a+8)
    | 78 => (s.regs.get? .x10).map fun a => .write (a+72)
    | _ => none)

inductive Traced (c : RunContext) : List Event → RAMMachine → RAMMachine → Prop where
  | nil (s : RAMMachine) : Traced c [] s s
  | next {s t u : RAMMachine} {off : Nat} {ev : Event} {es : List Event}
      (site : off ∈ sites) (pc : s.regs.get? .PC = some (c.addr off))
      (observed : observe c s off = ev)
      (retired : retire.run s = .ok true t) (tail : Traced c es t u) :
        Traced c (ev::es) s u

def iterationTrace (c : RunContext) (cursor : Nat) : List Event :=
  let dst := slotAddr c.space cursor
  [event c 32, event c 36, event c 40,
   event c 42 (some (.read (dst-16))), event c 46 (some (.read (dst-8))),
   event c 50 (some (.write dst)), event c 54 (some (.write (dst+8))),
   event c 58, event c 60]

def IterationExpected : Prop :=
  ∀ c s p cursor, Platform c → LoopHead c p s cursor → cursor < 12 → p.index.toNat < cursor →
    ∃ t q, Traced c (iterationTrace c cursor) s t ∧ LoopHead c q t (cursor-1) ∧
      q.link = p.link ∧ q.index = p.index ∧ q.count = p.count ∧
      t.regs.get? .x12 = s.regs.get? .x12 ∧ t.mem = (copyState c s cursor).mem

end Quic.RangeInsert.RISCV64
