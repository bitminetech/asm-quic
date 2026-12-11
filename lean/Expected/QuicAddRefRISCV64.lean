import Models.QuicAddRefRISCV64
import Models.RISCV64WordRAM
import Reference.QuicAddRef
import Expected.QuicPut24Contract

noncomputable section
namespace Quic.AddRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline Quic.Put24.Contract

abbrev Word := BitVec 64
structure Event where
  pc : Word
  fetch : List (Word × Nat)
  read : Option (Word × Nat)
  write : Option (Word × Nat)
  deriving DecidableEq

structure Lease (mapping : LinuxMapping) (s : RAMMachine)
    (scope : Word → Nat → MemoryAccessType mem_payload → Prop) (p : Word) : Prop where
  scopeRead : scope p 8 (.Load .Data)
  read : OrdinaryRead mapping s p 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p) (.Load .Data)).run s = .ok (.Virtaddr p) s
  aligned : p.toNat % 8 = 0

structure Call where
  initial : RAMMachine
  base : Word
  packet : Word
  input : Word
  stack : Word
  target : Word
  countPhysical : Word
  lowPhysical : Word
  highPhysical : Word
  map : LinuxMapping

def used (c : Call) : Word := mappedBytes c.map (c.packet + 48) 8
def lo (c : Call) : Word := mappedBytes c.map c.input 8
def hi (c : Call) : Word := mappedBytes c.map (c.input + 8) 8
def targetSlot (c : Call) : Word := c.packet + (used c <<< 4) + 64

structure Entry (c : Call) where
  footprint : Nat → Prop
  scope : Word → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM c.map footprint scope
  wordPlatform : StableWordRAM footprint
  pc : c.initial.regs.get? .PC = some c.base
  packetReg : c.initial.regs.get? .x10 = some c.packet
  inputReg : c.initial.regs.get? .x11 = some c.input
  stackReg : c.initial.regs.get? .x2 = some c.stack
  targetReg : c.initial.regs.get? .x1 = some c.target
  stackAligned : c.stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, c.initial.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∃ m, (translationMode .User).run c.initial = .ok m c.initial
  capacity : (used c).toNat < Quic.AddRef.capacity
  packetExtent : (Region.mk c.packet packetSize).Valid
  inputExtent : (Region.mk c.input refSize).Valid
  codeExtent : (Region.mk c.base 30).Valid
  packetInput : (Region.mk c.packet packetSize).Disjoint ⟨c.input, refSize⟩
  packetCode : (Region.mk c.packet packetSize).Disjoint ⟨c.base, 30⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (c.base + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (c.base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (c.base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((c.base + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules c.map c.initial
    (c.base + BitVec.ofNat 64 i) (half i) (half (i + 2))
  readCount : Lease c.map c.initial scope (c.packet + 48)
  readLow : Lease c.map c.initial scope c.input
  readHigh : Lease c.map c.initial scope (c.input + 8)
  lowAligned : (targetSlot c).toNat % 8 = 0
  highAligned : (targetSlot c + 8).toNat % 8 = 0
  writeLow : OrdinaryWordWrite c.initial (targetSlot c) c.lowPhysical
  writeHigh : OrdinaryWordWrite c.initial (targetSlot c + 8) c.highPhysical
  writeCount : OrdinaryWordWrite c.initial (c.packet + 48) c.countPhysical
  lowSeparate : ∀ i, i < 8 → ¬ footprint (c.lowPhysical + BitVec.ofNat 64 i).toNat
  highSeparate : ∀ i, i < 8 → ¬ footprint (c.highPhysical + BitVec.ofNat 64 i).toNat
  countSeparate : ∀ i, i < 8 → ¬ footprint (c.countPhysical + BitVec.ofNat 64 i).toNat
  /-- A contiguous, exclusive physical mapping for the packet being constructed. -/
  backing : Word
  backingExtent : (Region.mk backing packetSize).Valid
  lowBacking : c.lowPhysical = backing + BitVec.ofNat 64 (slotOffset (used c).toNat)
  highBacking : c.highPhysical = c.lowPhysical + 8
  countBacking : c.countPhysical = backing + 48

def run (c : Call) (t : RAMMachine) : Prop :=
  (retireSteps 12).run c.initial = .ok true t

def physicalByte (m : RAMMachine) (p : Word) : BitVec 8 := (m.mem[p.toNat]?).getD 0

def frameRef (c : Call) : FrameRef :=
  ⟨(lo c).extractLsb' 0 8, (lo c).extractLsb' 8 8, (lo c).extractLsb' 16 16,
    (lo c).extractLsb' 32 32, hi c⟩

def referenceBytes (c : Call) (e : Entry c) (t : RAMMachine) : Prop :=
  ∀ i, i < packetSize → physicalByte t (e.backing + BitVec.ofNat 64 i) =
    append (fun j => physicalByte c.initial (e.backing + BitVec.ofNat 64 j))
      (used c).toNat (frameRef c) i


def fetches (pc : Word) (off : Nat) : List (Word × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else if isRVC (half off) then [(pc, 2)] else [(pc, 2), (pc + 2, 2)]

def reads (packet input : Word) : Nat → Option (Word × Nat)
  | 0 => some (packet + 48, 8)
  | 12 => some (input, 8)
  | 14 => some (input + 8, 8)
  | _ => none

def writes (packet dst : Word) : Nat → Option (Word × Nat)
  | 16 => some (dst, 8)
  | 18 => some (dst + 8, 8)
  | 22 => some (packet + 48, 8)
  | _ => none

def observe (s : RAMMachine) (off : Nat) : Event :=
  let pc := (s.regs.get? .PC).getD 0
  let p := (s.regs.get? .x10).getD 0
  let i := (s.regs.get? .x11).getD 0
  let dst := (s.regs.get? .x13).getD 0
  ⟨pc, fetches pc off, reads p i off, writes p dst off⟩

def publicTrace (c : Call) : List Event :=
  offsets.map fun off =>
    let pc := c.base + BitVec.ofNat 64 off
    ⟨pc, fetches pc off, reads c.packet c.input off, writes c.packet (targetSlot c) off⟩

inductive Observed : List Nat → RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Observed [] s [] s
  | next {off : Nat} {sites : List Nat} {s t u : RAMMachine} {rest : List Event} :
      (retireFetched executeSite).run s = .ok true t →
      Observed sites t rest u → Observed (off :: sites) s (observe s off :: rest) u

def fits (region : Region) (address : Word) (width : Nat) : Prop :=
  region.base.toNat ≤ address.toNat ∧ address.toNat + width ≤ region.base.toNat + region.size

def Fits (c : Call) (event : Event) : Prop :=
  (∀ a w, (a,w) ∈ event.fetch → fits ⟨c.base, 30⟩ a w) ∧
  (∀ a w, event.read = some (a,w) → fits ⟨c.packet, packetSize⟩ a w ∨ fits ⟨c.input, refSize⟩ a w) ∧
  (∀ a w, event.write = some (a,w) → fits ⟨c.packet, packetSize⟩ a w)

def All (P : (c : Call) → Entry c → RAMMachine → Prop) : Prop :=
  ∀ c e t, run c t → P c e t

def status : Prop := All fun _ _ t => t.regs.get? .x10 = some 0
def output : Prop := All fun c e t => referenceBytes c e t
def frame : Prop := All fun c _ t => ∀ i : Nat,
    (∀ j, j < 8 → i ≠ (c.lowPhysical + BitVec.ofNat 64 j).toNat) →
    (∀ j, j < 8 → i ≠ (c.highPhysical + BitVec.ofNat 64 j).toNat) →
    (∀ j, j < 8 → i ≠ (c.countPhysical + BitVec.ofNat 64 j).toNat) →
    t.mem[i]? = c.initial.mem[i]?

def returnedState : Prop := All fun c _ t =>
  t.regs.get? .PC = some c.target ∧ t.regs.get? .x2 = some c.stack ∧
  ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = c.initial.regs.get? r

def execution : Prop := ∀ c (_ : Entry c), ∃ t, run c t ∧ Observed offsets c.initial (publicTrace c) t

def footprint : Prop := ∀ c (_ : Entry c) events t,
  Observed offsets c.initial events t → events = publicTrace c ∧ ∀ event ∈ events, Fits c event

def PublicEq (c d : Call) : Prop :=
  c.base = d.base ∧ c.packet = d.packet ∧ c.input = d.input ∧ used c = used d

def traceGuarantee : Prop := ∀ c d (_ : Entry c) (_ : Entry d) a b t u,
  Observed offsets c.initial a t → Observed offsets d.initial b u → PublicEq c d → a = b

def rollback : Prop := All fun c _ t => t.regs.get? .x10 ≠ some 0 → t.mem = c.initial.mem

def contract : Requirements := requirements
  { image := image.map UInt8.ofBitVec
    loading := LoadPreserved .linuxRV
    status := status
    capacity := status
    output := output
    independence := output
    rollback := rollback
    commits := status ∧ output
    footprint := footprint ∧ frame
    abi := returnedState
    execution := execution
    trace := traceGuarantee
    disclosure := output ∧ frame
    timing := ∀ cost : Event → Nat, ∀ c d (_ : Entry c) (_ : Entry d) a b t u,
      Observed offsets c.initial a t → Observed offsets d.initial b u → PublicEq c d →
      (a.map cost).sum = (b.map cost).sum
    interaction := footprint }

def LinuxExpected : Prop := Equal contract

end Quic.AddRef.RISCV64
