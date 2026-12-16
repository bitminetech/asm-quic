import Models.RISCV64Resident
import Models.RISCV64WordRAM
import Expected.QuicAssignIDsBaseline

set_option maxHeartbeats 1500000

noncomputable section
namespace Quic.AssignIDs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM


def fetchBytes : List (BitVec 8) :=
  [0x8c, 0x61, 0xaa, 0x95, 0x03, 0x36, 0x05, 0x3a, 0x2a, 0x96, 0x9c, 0x69,
   0x85, 0x42, 0xae, 0x02, 0x96, 0x95, 0xb4, 0x75, 0x98, 0x71, 0x93, 0x08,
   0x00, 0x16, 0xfd, 0x53, 0x63, 0xfc, 0xe6, 0x02, 0x03, 0xb8, 0x85, 0x08,
   0x01, 0x45, 0x63, 0x0d, 0x78, 0x00, 0xb3, 0x02, 0x18, 0x03, 0xb2, 0x92,
   0x03, 0xb3, 0x02, 0x02, 0x63, 0x13, 0x73, 0x00, 0x16, 0x85, 0x03, 0xb8,
   0x82, 0x01, 0xe5, 0xb7, 0x11, 0xc9, 0x93, 0x92, 0x26, 0x00, 0xb3, 0xe2,
   0xf2, 0x00, 0x23, 0x30, 0x55, 0x02, 0x85, 0x06, 0xb4, 0xf5, 0xe9, 0xb7,
   0x01, 0x45, 0x82, 0x80, 0x13, 0x00]

def bodyLength : Nat := 88

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 4, 8, 10, 12, 14, 16, 18, 20, 22, 26, 28, 32, 36, 38, 42, 46, 48, 52, 56, 58, 62, 64, 66, 70, 74, 78, 80, 82, 84, 86]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, ← encdec_backwards (halfword (offset + 2) ++ low))

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, dataWidth) => execute_STORE imm src dst dataWidth
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (offset, rhs, lhs, op) => execute_BTYPE offset rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

/-- Data observations are taken from the decoded instruction's register operands. -/
def observed (width : Nat) (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  match inst with
  | .LOAD (imm, src, _, _, dataWidth) =>
    let ptr ← rX_bits src
    return ⟨pc, width, some (ptr + sign_extend (m := 64) imm, dataWidth), none⟩
  | .STORE (imm, _, dst, dataWidth) =>
    let ptr ← rX_bits dst
    return ⟨pc, width, none, some (ptr + sign_extend (m := 64) imm, dataWidth)⟩
  | _ => return ⟨pc, width, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed (if (← get_arch_pc ()).toNat % 4 = 0 then 4 else width) inst
    if ← retireDecoded scalar width inst then return some event else return none
  | none => return none

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {events : List Access} {s t u : RAMMachine} {e : Access}
      (atPC : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes events t u) :
      Executes (e :: events) s u

open Quic.Put24.Contract (Load)
open Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  layout : Layout
  input : Input
  outside : List (Baseline.Region × Bool)
  stack : Address
  mapping : LinuxMapping
  physicalAt : Address → Address
  footprint : Nat → Prop

def liveByte (s : Guest) (m : RAMMachine) (a : Address) : BitVec 8 :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def byte (s : Guest) : Address → BitVec 8 := liveByte s s.machine

def liveMapping (s : Guest) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def word (s : Guest) (a : Address) : Word :=
  mappedBytes (liveMapping s s.machine) a 8

def key (l : Load .linuxRV) (s : Guest) : Public := publicKey l s.stack s.layout s.input

/-- A word grant is scoped to the current machine. In particular, an ID load
in a later pass sees any ID written by an earlier pass. -/
structure ReadGrant (s : Guest) (m : RAMMachine) (a : Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  granted : OrdinaryRead (liveMapping s m) m a 8 (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  geometry : Geometry .linuxRV (key l s)
  borrowed : Borrowed .linuxRV (key l s) s.outside
  wellFormed : WellFormed s.layout s.input
  layout : LayoutAgreement s.layout s.input (word s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (returnPC l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  argState : s.machine.regs.get? .x10 = some s.layout.state
  argLocator : s.machine.regs.get? .x11 = some s.layout.offset
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∀ t, ControlsAgree s.machine t →
    ∃ mode, (LeanRV64D.Functions.translationMode .User).run t = .ok mode t
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : s.stack.toNat % 16 = 0
  returnAligned : (returnPC l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (returnPC l)
  fetch : ∀ t, ResidentFrame s.footprint s.machine t → ∀ j ∈ sites,
    InitialFetchGranules s.mapping t (address l.actualEntry j) (halfword j) (halfword (j + 2))
  dataRead : ∀ t, ResidentFrame s.footprint s.machine t →
    ∀ a ∈ readAddresses (key l s), ReadGrant s t a
  dataWrite : ∀ t, ResidentFrame s.footprint s.machine t →
    ∀ a ∈ writeAddresses (key l s), OrdinaryWordWrite t a (s.physicalAt a)
  physicalWrite : ∀ a ∈ writeAddresses (key l s), ∀ j < 8,
    s.physicalAt (address a j) = address (s.physicalAt a) j
  writableUnprotected : ∀ a ∈ writeAddresses (key l s), ∀ j < 8,
    ¬ s.footprint (address (s.physicalAt a) j).toNat
  writableNoSynonym : ∀ a ∈ writeAddresses (key l s), ∀ i, ∀ j < 8,
    s.physicalAt i = address (s.physicalAt a) j → i = address a j

def registered : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := key
  input := Guest.input
  outside := Guest.outside
  run := fun l s es t =>
    (∃ m, t = {s with machine := m} ∧ Executes es s.machine m ∧
      m.regs.get? .PC = some (returnPC l)) ∧ (∀ e ∈ es, e.pc ≠ returnPC l)
  byte := byte
  word := word
  status := fun s => (s.machine.regs.get? .x10).getD 0
  abi := fun l s t => t.machine.regs.get? .PC = some (returnPC l) ∧ ControlsAgree s.machine t.machine
  permissions := fun s t => ResidentFrame s.footprint s.machine t.machine
  effects := fun s t => ControlsAgree s.machine t.machine

end Quic.AssignIDs.RISCV64
