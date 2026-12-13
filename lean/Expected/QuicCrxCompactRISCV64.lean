import Models.RISCV64WordRAM
import Expected.QuicCrxCompactLinked

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load Event Fits)

def bytes : List (BitVec 8) := rvBytes.map UInt8.toBitVec
def offsets : List Nat := (List.range (rvBytes.length / 4)).map (4 * ·)
def halfword (i : Nat) : BitVec 16 := bytes[i+1]! ++ bytes[i]!

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def execute : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .JAL (off, dst) => execute_JAL off dst
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def observe (inst : instruction) : SailM Observation := do
  let pc ← get_arch_pc ()
  let data ← match inst with
    | .LOAD (imm, src, _, _, size) => do
      let a ← rX_bits src
      pure [Event.mk .read (a + sign_extend (m := 64) imm) size]
    | .STORE (imm, _, base, size) => do
      let a ← rX_bits base
      pure [Event.mk .write (a + sign_extend (m := 64) imm) size]
    | _ => pure []
  return ⟨⟨.fetch, pc, 4⟩, data, []⟩

def fetchedStep : SailM (Option Observation) := do
  match ← fetchDecode with
  | none => return none
  | some inst =>
    let event ← observe inst
    if ← retireDecoded execute 4 inst then return some event else return none

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Word → Word
  footprint : Nat → Prop
  outside : List (Region × Bool)

def liveByte (s : Guest) (m : RAMMachine) (a : Word) : BitVec 8 :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def view (s : Guest) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨reg s.machine .x10, reg s.machine .x11, reg s.machine .x2, l.actualEntry, resume l⟩

def MetadataWord (k : Public) (a : Word) : Prop :=
  a.toNat % 8 = 0 ∧ Fits ⟨offset k.space baseOffset, 88⟩ ⟨.read, a, 8⟩

def ReadScope (k : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ MetadataWord k a) ∨ (width = 1 ∧ (blockLoan k).Contains a)

/-- Ordinary RAM grants are anchored to the entry guest, and each load
    uses the live view of mapped bytes after any preceding writes. -/
structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (resume l)
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17],
    (s.machine.regs.get? r).isSome
  entryAligned : l.actualEntry.toNat % 4 = 0
  returnAligned : (resume l).toNat % 2 = 0
  callerExec : ∀ j < 6, s.mapping.executable (offset l.actualCall j)
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  user : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∀ m, ControlsAgree s.machine m →
    ∃ mode, (translationMode .User).run m = .ok mode m
  code : ∀ i < bytes.length,
    liveByte s s.machine (offset l.actualEntry i) = bytes[i]! ∧
    s.footprint (s.physicalAt (offset l.actualEntry i)).toNat
  fetchGrant : ∀ m, ProtectedFrame s.footprint s.machine m → ∀ i ∈ offsets,
    InitialFetchGranules (view s m) m (offset l.actualEntry i) (halfword i) (halfword (i+2))
  readGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a w, ReadScope (key l s) a w →
      OrdinaryRead (view s m) m a w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  wordGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a, MetadataWord (key l s) a → OrdinaryWordWrite m a (s.physicalAt a)
  byteGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a, (blockLoan (key l s)).Contains a → OrdinaryByteWrite m a (s.physicalAt a)
  wordContiguous : ∀ a, MetadataWord (key l s) a → ∀ i < 8,
    s.physicalAt (offset a i) = offset (s.physicalAt a) i
  writeUnprotected : ∀ a, ((spaceLoan (key l s)).Contains a ∨ (blockLoan (key l s)).Contains a) →
    ¬ s.footprint (s.physicalAt a).toNat
  noSynonym : ∀ a, ((spaceLoan (key l s)).Contains a ∨ (blockLoan (key l s)).Contains a) →
    ∀ other, s.physicalAt a = s.physicalAt other → a = other

def step (returnPC : Word) (s : Guest) (o : Observation) (t : Guest) : Prop :=
  s.machine.regs.get? .PC ≠ some returnPC ∧ fetchedStep.run s.machine = .ok (some o) t.machine ∧
    {t with machine := s.machine} = s

def frame (s t : Guest) : Prop :=
  ProtectedFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def machine : Machine .linuxRV where
  State := Guest
  image := linkedImage .linuxRV
  key := key
  entry := Loaded
  outside := Guest.outside
  step := fun l => step (resume l)
  byte := fun s => liveByte s s.machine
  complete := fun l s => s.machine.regs.get? .PC = some (resume l)
  abi := fun l s t => t.machine.regs.get? .PC = some (resume l) ∧ frame s t
  status := fun s => reg s.machine .x10

def LinuxExpected : Prop := Baseline.Equal (requirements machine)

end Quic.CrxCompact.RISCV64
