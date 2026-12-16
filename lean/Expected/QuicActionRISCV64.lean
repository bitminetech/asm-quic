import Models.RISCV64Resident
import Models.RISCV64WordRAM
import Expected.QuicActionImages

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Registered
open Quic.Put24.Contract (Load)
open Quic.Baseline (Region)

def image : List UInt8 := imageRV ++ [0x01, 0x00]

def offsets : List Nat :=
  [0, 4, 8, 12, 16, 18, 22, 24, 28, 30, 32, 34, 36, 38, 40, 44, 46, 48, 50, 54, 58, 60, 62, 64]

def halfword (j : Nat) : BitVec 16 :=
  image[j+1]!.toBitVec ++ image[j]!.toBitVec

def expand (i : instruction) : instruction :=
  let result := match i with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (src, dst) => execute_C_ADD src dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs scalar => scalar
  | _ => i

def executeInstruction (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | .LOAD (imm, src, dst, signed, n) => execute_LOAD imm src dst signed n
  | .STORE (imm, src, dst, n) => execute_STORE imm src dst n
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def observe (pc : Address) (width : Nat) (i : instruction) : SailM InstructionEvent := do
  let fetchWidth := if pc.toNat % 4 = 0 then 4 else width
  match expand i with
  | .LOAD (imm, src, _, _, n) =>
    let base ← rX_bits src
    return ⟨pc, fetchWidth, some (base + imm.signExtend 64, n.toNat), none⟩
  | .STORE (imm, _, dst, n) =>
    let base ← rX_bits dst
    return ⟨pc, fetchWidth, none, some (base + imm.signExtend 64, n.toNat)⟩
  | _ => return ⟨pc, fetchWidth, none, none⟩

structure Guest where
  machine : RAMMachine
  physical : Address → Address
  readable : Address → Prop
  executable : Address → Prop
  footprint : Nat → Prop
  extent : Nat

def view (s : Guest) (m : RAMMachine) : LinuxMapping :=
  ⟨fun a => (m.mem[(s.physical a).toNat]?).getD 0, s.executable, s.readable⟩

def word (s : Guest) (a : Address) : Address := mappedBytes (view s s.machine) a 8

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def key (l : Load .linuxRV) (s : Guest) : Public :=
  let actions := reg s.machine .x10
  let request := reg s.machine .x11
  ⟨l.actualEntry, actions, s.extent, request, reg s.machine .x12, reg s.machine .x2,
    continuation l, (word s (address actions 16)).toNat, (word s (address request 8)).toNat⟩

structure Entry (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  geometry : Geometry .linuxRV image (key l s)
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (continuation l)
  registers : ∀ r ∈ [.x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15],
    (s.machine.regs.get? r).isSome
  align : l.actualEntry.toNat % 4 = 0
  stack : (key l s).stack.toNat % 16 = 0
  returnAlign : (continuation l).toNat % 2 = 0
  returnExec : s.executable (continuation l)
  listSize : (word s (key l s).actions).toNat = s.extent
  listOffset : word s (address (key l s).actions 8) = 24
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  mstatus : ∃ bits : Address, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.machine.regs.get? .cur_privilege = some .User
  mode : ∃ mode, (translationMode .User).run s.machine = .ok mode s.machine
  fetch : ∀ live, ResidentFrame s.footprint s.machine live → ∀ j ∈ offsets,
    InitialFetchGranules (view s live) live (address l.actualEntry j)
      (halfword j) (halfword (j + 2))
  read : ∀ live, ResidentFrame s.footprint s.machine live →
    ∀ a w, (a, w) ∈ expectedReads .linuxRV (key l s) →
      OrdinaryRead (view s live) live a w (.Load .Data) ∧
        (transform_effective_address (.Virtaddr a) (.Load .Data)).run live = .ok (.Virtaddr a) live
  store : ∀ live, ResidentFrame s.footprint s.machine live →
    ∀ a, (a, 8) ∈ expectedWrites (key l s) → OrdinaryWordWrite live a (s.physical a)
  protectedCode : ∀ i < image.length,
    s.footprint (s.physical (address l.actualEntry i)).toNat
  protectedInput : ∀ a w, (a, w) ∈ expectedReads .linuxRV (key l s) →
    -- The count is intentionally written at the end, after every ordinary load.
    a ≠ address (key l s).actions 16 →
    ∀ j < w, s.footprint (s.physical (address a j)).toNat
  storeLayout : ∀ a, (a, 8) ∈ expectedWrites (key l s) → ∀ j < 8,
    s.physical (address a j) = address (s.physical a) j ∧
    ¬ s.footprint (address (s.physical a) j).toNat
  storeNoSynonym : ∀ a, (a, 8) ∈ expectedWrites (key l s) →
    ∀ x, ¬ (Region.mk a 8).Contains x → ∀ j < 8, s.physical x ≠ address (s.physical a) j

inductive Executes (target : Address) :
    List InstructionEvent → RAMMachine → RAMMachine → Prop where
  | returned {m : RAMMachine} (pc : m.regs.get? .PC = some target) : Executes target [] m m
  | next {trace : List InstructionEvent} {s t next : RAMMachine} {event : InstructionEvent}
      {pc : Address} {width : Nat} {i : instruction}
      (atPC : s.regs.get? .PC = some pc) (inside : pc ≠ target)
      (decoded : fetchDecode.run s = .ok (some (width, i)) s)
      (observed : (observe pc width i).run s = .ok event s)
      (retired : (retireFetched executeInstruction).run s = .ok true next)
      (tail : Executes target trace next t) : Executes target (event :: trace) s t

def registered : Model .linuxRV where
  Initial := Guest
  Final := Guest
  image := image
  initial := Entry
  key := key
  kind := fun s => word s (reg s.machine .x11)
  execute := fun l s trace effects t =>
    Executes (continuation l) trace s.machine t.machine ∧
      {t with machine := s.machine} = s ∧ effects = []
  before := fun s => (view s s.machine).byteAt
  after := fun t => (view t t.machine).byteAt
  status := fun t => reg t.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (continuation l) ∧
    ControlsAgree s.machine t.machine ∧ {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine

def LinuxExpected : Prop := Quic.Baseline.Equal registered.Requirements

end Quic.Action.RISCV64
