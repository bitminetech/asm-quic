import Models.RISCV64WordRAM
import Expected.QuicCryptoUnackedLinked

set_option maxHeartbeats 1500000

noncomputable section
namespace Quic.CryptoUnacked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)


def fetchBytes : List (BitVec 8) := rvImage.map UInt8.toBitVec

def bodyLength : Nat := 148
def sites : List Nat := rvSites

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
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_XOR (rhs, dst) => execute_C_XOR rhs dst
    | .C_AND (rhs, dst) => execute_C_AND rhs dst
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
  sent : UInt64
  slots : Nat → Record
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

def key (l : Load .linuxRV) (s : Guest) : Public :=
  publicKey l s.stack s.layout s.slots

/-- A grant uses the current physical RAM through the guest's mapping. -/
structure ReadGrant (s : Guest) (m : RAMMachine) (a : Address) (n : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  granted : OrdinaryRead (liveMapping s m) m a n (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  linked : Linked .linuxRV l (byte s)
  geometry : Geometry .linuxRV rvImage.length (callerBytes .linuxRV).length (key l s)
  borrowed : Borrowed .linuxRV rvImage.length (callerBytes .linuxRV).length (key l s) s.outside
  wellFormed : WellFormed s.layout s.slots
  layout : Agreement s.layout s.sent s.slots (byte s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (returnPC l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  argState : s.machine.regs.get? .x10 = some s.layout.state
  argRequest : s.machine.regs.get? .x11 = some s.layout.request
  argResult : s.machine.regs.get? .x12 = some s.layout.result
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
  callerExecutable : ∀ j, j < (callerBytes .linuxRV).length →
    s.mapping.executable (Quic.CryptoUnacked.address l.actualCall j)
  fetch : ∀ t, ProtectedFrame s.footprint s.machine t → ∀ j ∈ sites,
    InitialFetchGranules (liveMapping s t) t (Quic.CryptoUnacked.address l.actualEntry j)
      (halfword j) (halfword (j + 2))
  dataRead : ∀ t, ProtectedFrame s.footprint s.machine t → ∀ a n,
    (n = 1 ∨ n = 8) →
    (fits s.layout.stateRegion a n ∨ fits s.layout.requestRegion a n) → ReadGrant s t a n
  dataWrite : ∀ t, ProtectedFrame s.footprint s.machine t →
    OrdinaryWordWrite t s.layout.result (s.physicalAt s.layout.result)
  physicalWrite : ∀ j < 8, s.physicalAt (Quic.CryptoUnacked.address s.layout.result j) =
    Quic.CryptoUnacked.address (s.physicalAt s.layout.result) j
  writableUnprotected : ∀ j < 8,
    ¬ s.footprint (Quic.CryptoUnacked.address (s.physicalAt s.layout.result) j).toNat
  writableNoSynonym : ∀ i, ∀ j < 8,
    s.physicalAt i = Quic.CryptoUnacked.address (s.physicalAt s.layout.result) j →
      i = Quic.CryptoUnacked.address s.layout.result j

def registered : Model .linuxRV where
  State := Guest
  image := rvImage
  codeSize := rvImage.length
  callerSize := (callerBytes .linuxRV).length
  entry := Loaded
  key := key
  outside := Guest.outside
  sent := Guest.sent
  slots := Guest.slots
  run := fun l s es t =>
    (∃ m, t = {s with machine := m} ∧ Executes es s.machine m ∧
      m.regs.get? .PC = some (returnPC l)) ∧ (∀ e ∈ es, e.pc ≠ returnPC l)
  byte := byte
  status := fun s => (s.machine.regs.get? .x10).getD 0
  abi := fun l s t => t.machine.regs.get? .PC = some (returnPC l) ∧ ControlsAgree s.machine t.machine
  permissions := fun s t => ProtectedFrame s.footprint s.machine t.machine
  effects := fun s t => ControlsAgree s.machine t.machine

end Quic.CryptoUnacked.RISCV64
