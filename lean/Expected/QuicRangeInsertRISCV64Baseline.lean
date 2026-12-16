import Models.RISCV64Resident
import Expected.QuicPut24Contract
import Expected.QuicRangeInsertRISCV64Call

noncomputable section
namespace Quic.RangeInsert.RISCV64

open Quic.RISCV64.LinuxRAM Quic.Baseline
open LeanRV64D (Register)
open Quic.Put24.Contract (Load LoadPreserved ExternalAction)

structure Invocation where
  context : RunContext
  inputs : ScalarInputs

def stack (a : Invocation) : BitVec 64 := (a.context.initial.regs.get? .x2).getD 0
def statusWord (t : RAMMachine) : BitVec 64 := (t.regs.get? .x10).getD 0

def linkedEntry : BitVec 64 := 0x54620

def callerSuffix : List UInt8 :=
  [0xde, 0x8e, 0x11, 0xa0, 0xda, 0x8e, 0xf6, 0xf8, 0xd2, 0xfc,
   0x4e, 0x85, 0x8c, 0x18, 0xb0, 0x18, 0xef, 0x00, 0xe0, 0x03,
   0x23, 0x30, 0x0c, 0x00, 0x21, 0xa0]

def continuation (load : Load .linuxRV) : BitVec 64 := load.actualCall + 4

structure LoadedEntry (load : Load .linuxRV) (a : Invocation) : Prop where
  core : CallEntry a.context a.inputs
  base : a.context.base = load.actualEntry
  linked : load.linkedEntry = linkedEntry
  displacement : load.displacement = 62
  codeExtent : (Region.mk load.actualEntry 88).Valid
  callerExtent : (Region.mk (load.actualCall - 16) callerSuffix.length).Valid
  callerBytes : ∀ i (h : i < callerSuffix.length),
    (a.context.map a.context.initial).byteAt (load.actualCall - 16 + BitVec.ofNat 64 i) = callerSuffix[i].toBitVec
  returnReg : a.inputs.link = continuation load
  linear : LinearState a.context
  indexExtent : (Region.mk a.context.indexPtr 8).Valid
  pnExtent : (Region.mk a.context.pnPtr 8).Valid
  indexLease : (Region.mk a.context.space spaceSize).Disjoint ⟨a.context.indexPtr, 8⟩
  pnLease : (Region.mk a.context.space spaceSize).Disjoint ⟨a.context.pnPtr, 8⟩
  codeLease : (Region.mk a.context.space spaceSize).Disjoint ⟨load.actualEntry, 88⟩
  callerLease : (Region.mk a.context.space spaceSize).Disjoint ⟨load.actualCall - 16, callerSuffix.length⟩
  codePhysical : ∀ i, i < 88 →
    a.context.footprint (a.context.physical (load.actualEntry + BitVec.ofNat 64 i)).toNat
  callerPhysical : ∀ i, i < callerSuffix.length →
    a.context.footprint (a.context.physical (load.actualCall - 16 + BitVec.ofNat 64 i)).toNat
  indexPhysical : ∀ i, i < 8 →
    a.context.footprint (a.context.physical (a.context.indexPtr + BitVec.ofNat 64 i)).toNat
  pnPhysical : ∀ i, i < 8 →
    a.context.footprint (a.context.physical (a.context.pnPtr + BitVec.ofNat 64 i)).toNat
  stackAlign : (stack a).toNat % 16 = 0

structure Public where
  base : BitVec 64
  space : BitVec 64
  indexPtr : BitVec 64
  pnPtr : BitVec 64
  sp : BitVec 64
  ret : BitVec 64
  count : BitVec 64
  index : BitVec 64

def publicKey (load : Load .linuxRV) (a : Invocation) : Public :=
  ⟨load.actualEntry, a.context.space, a.context.indexPtr, a.context.pnPtr, stack a,
    continuation load, count a.context, index a.context⟩

def countNat (a : Invocation) := (count a.context).toNat
def indexNat (a : Invocation) := (index a.context).toNat
def packetValue (a : Invocation) := UInt64.ofBitVec (packet a.context)
def address (a : Invocation) := physicalSpace a.context

abbrev Runs (_load : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop :=
  Traced a.context (callTrace a.context) a.context.initial t

def Executions (P : Load .linuxRV → Invocation → RAMMachine → Prop) : Prop :=
  ∀ load a t, LoadedEntry load a → Runs load a t → P load a t

def Refines : Prop :=
  Executions fun _ s t =>
    bytes t = memoryAfter (bytes s.context.initial) (address s) (countNat s) (indexNat s) (packetValue s)

def Rollback : Prop :=
  Executions fun _ s t => statusWord t ≠ 0 → bytes t = bytes s.context.initial

def Frame : Prop :=
  Executions fun _ s t => ∀ a,
    (Changed (address s) (countNat s) (indexNat s) a → address s ≤ a ∧ a < address s + spaceSize) ∧
    (¬ Changed (address s) (countNat s) (indexNat s) a → bytes t a = bytes s.context.initial a)

def writtenByte (s : Invocation) (a : Nat) : UInt8 :=
  if a < address s + countOffset + 8 then
    UInt8.ofNat ((nextCount (countNat s) (indexNat s)) / 256 ^ (a - (address s + countOffset)))
  else if a < slotAddress (address s) (indexNat s + 1) then
    UInt8.ofNat ((packetValue s).toNat / 256 ^ ((a - slotAddress (address s) (indexNat s)) % 8))
  else bytes s.context.initial (a - 16)

def withinWord (r : Region) (a : BitVec 64) : Prop :=
  ∀ k, k < 8 → r.Contains (a + BitVec.ofNat 64 k)

def permitted (a : Invocation) (e : Event) : Prop :=
  match e.data with
  | none => True
  | some (.read ptr) =>
    withinWord ⟨a.context.space, spaceSize⟩ ptr ∨ withinWord ⟨a.context.indexPtr, 8⟩ ptr ∨
      withinWord ⟨a.context.pnPtr, 8⟩ ptr
  | some (.write ptr) => withinWord ⟨a.context.space, spaceSize⟩ ptr

def DataBounds : Prop :=
  Executions fun _ a _ => ∀ e ∈ callTrace a.context, permitted a e

def PublicTrace : Prop :=
  ∀ (load other : Load .linuxRV) a b, LoadedEntry load a → LoadedEntry other b →
    publicKey load a = publicKey other b → callTrace a.context = callTrace b.context

def duration (charge : Nat) (cost : Event → Nat) (trace : List Event) : Nat :=
  trace.length * charge + (trace.map cost).sum

def PublicTime : Prop :=
  ∀ (load other : Load .linuxRV) a b, LoadedEntry load a → LoadedEntry other b →
    publicKey load a = publicKey other b → ∀ charge cost,
    duration charge cost (callTrace a.context) = duration charge cost (callTrace b.context)

def ordinary (base : BitVec 64) : List (BitVec 64) := sites.map (fun n => base + BitVec.ofNat 64 n)

def actions (base : BitVec 64) (trace : List Event) : List ExternalAction :=
  trace.filterMap (fun e => if e.pc ∈ ordinary base then none else some .os)

def Internal : Prop :=
  Executions fun _ a _ => actions a.context.base (callTrace a.context) = []

def Bounded : Prop :=
  (∀ (load : Load .linuxRV) a, LoadedEntry load a → ∃ t, Runs load a t) ∧
    Executions fun _ a _ => (callTrace a.context).length ≤ 120

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := imageBytes.map UInt8.ofBitVec
    loading := LoadPreserved .linuxRV
    status := Executions fun _ s t => statusWord t = (status (countNat s) (indexNat s)).toBitVec
    capacity := Executions fun _ s t => statusWord t = if countNat s ≤ 12 ∧ indexNat s ≤ countNat s then 0 else 2
    output := Refines
    independence := Executions fun _ s t => ∀ a,
      Changed (address s) (countNat s) (indexNat s) a → bytes t a = writtenByte s a
    rollback := Rollback
    commits := Rollback ∧ Refines
    footprint := Frame ∧ DataBounds
    abi := Executions fun load a t =>
      t.regs.get? .PC = some (continuation load) ∧ t.regs.get? .x1 = some (continuation load) ∧
      ResidentFrame a.context.footprint a.context.initial t
    execution := Bounded
    trace := PublicTrace
    disclosure := Refines ∧ Frame
    timing := PublicTime
    interaction := Internal }

def LinuxExpected : Prop := Equal requirements

end Quic.RangeInsert.RISCV64
