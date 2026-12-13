import Models.RISCV64WordRAM
import Expected.QuicRecvPNBaseline

noncomputable section

namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

def halfword (code : Linked.Code) (off : Nat) : BitVec 16 :=
  code.bytes[off + 1]!.toBitVec ++ code.bytes[off]!.toBitVec

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_ADDI16SP v => execute_C_ADDI16SP v
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, u, w) => execute_LOAD imm src dst u w
  | .STORE (imm, src, dst, w) => execute_STORE imm src dst w
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def observed (width : Nat) (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  let granule := if pc.toNat % 4 = 0 then 4 else width
  let event := Access.mk pc pc granule
  match inst with
  | .LOAD (imm, src, _, _, dataWidth) =>
    let ptr ← rX_bits src
    return event (some (ptr + sign_extend (m := 64) imm, dataWidth)) none
  | .STORE (imm, _, src, dataWidth) =>
    let ptr ← rX_bits src
    return event none (some (ptr + sign_extend (m := 64) imm, dataWidth))
  | _ => return event none none

def fetchedStep : SailM (Option (instruction × Access)) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed width inst
    if ← retireDecoded scalar width inst then return some (inst, event) else return none
  | none => return none

structure Guest where
  machine : RAMMachine
  layout : Layout
  outside : List (Baseline.Region × Bool)
  stack : Address
  mapping : LinuxMapping
  physicalAt : Address → Address
  protectedRAM : Nat → Prop

def liveByte (g : Guest) (m : RAMMachine) (a : Address) : BitVec 8 :=
  (m.mem[(g.physicalAt a).toNat]?).getD 0

def liveMapping (g : Guest) (m : RAMMachine) : LinuxMapping :=
  {g.mapping with byteAt := liveByte g m}

def liveWord (g : Guest) (m : RAMMachine) (a : Address) : Word :=
  mappedBytes (liveMapping g m) a 8

def callsAt (l : Load .linuxRV) (g : Guest) (inst : instruction)
    (event : Access) (t : RAMMachine) : List Call :=
  match inst with
  | .JAL (_, .Regidx 1) =>
    let space := (t.regs.get? .x10).getD 0
    let idx := (t.regs.get? .x11).getD 0
    let target := (t.regs.get? .PC).getD 0
    let insert := target == Linked.insertEntry l
    let pn := if insert then (t.regs.get? .x12).getD 0 else 0
    [⟨if insert then .insert else .remove, target, event.pc, (t.regs.get? .x1).getD 0,
      (t.regs.get? .x2).getD 0, space, idx, pn, (liveWord g t (addr space countOffset)).toNat,
      (liveWord g t idx).toNat, if insert then (liveWord g t pn).toNat else 0⟩]
  | _ => []

def sites (l : Load .linuxRV) : List Address :=
  (Linked.recvRV.starts.map (addr l.actualEntry)) ++
  (Linked.insertRV.starts.map (addr (Linked.insertEntry l))) ++
  (Linked.removeRV.starts.map (addr (Linked.removeEntry l)))

inductive Executes (l : Load .linuxRV) (g : Guest) :
    RAMMachine → List Access → List Call → RAMMachine → Prop where
  | done (s : RAMMachine) (ret : s.regs.get? .PC = some (retPC l)) : Executes l g s [] [] s
  | next {s u t : RAMMachine} {i : instruction} {e : Access} {es : List Access} {cs : List Call}
      (pc : s.regs.get? .PC = some e.pc) (inside : e.pc ∈ sites l)
      (notReturned : e.pc ≠ retPC l)
      (retired : fetchedStep.run s = .ok (some (i, e)) u)
      (tail : Executes l g u es cs t) :
      Executes l g s (e :: es) (callsAt l g i e u ++ cs) t

/-- The shared leaf frame permits only its declared caller-save registers.
This receiver also has a temporary link and stack pointer, s3–s8, and the
remaining caller-save temporaries t3–t6. The receiver must restore every
nonvolatile register at return. Neither frame relaxes the translation CSRs. -/
def Transient (r : Register) : Prop :=
  ScratchRegister r ∨ r = .x1 ∨ r = .x2 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
    r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 ∨ r = .x31

def CallFrame (g : Guest) (t : RAMMachine) : Prop :=
  (∀ r, ¬ Transient r → g.machine.regs.get? r = t.regs.get? r) ∧
  (∀ i, g.protectedRAM i → g.machine.mem[i]? = t.mem[i]?)

def entryBytes (g : Guest) (a : Nat) : UInt8 :=
  UInt8.ofBitVec (liveByte g g.machine (BitVec.ofNat 64 a))

structure ReadGrant (g : Guest) (t : RAMMachine) (a : Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  granted : OrdinaryRead (liveMapping g t) t a 8 (.Load .Data)

def MayRead (g : Guest) (a : Address) : Prop :=
  a.toNat % 8 = 0 ∧ (Fits g.layout.spaceRegion a 8 ∨ Fits g.layout.packetRegion a 8 ∨
    Fits (stackRegion .linuxRV g.stack) a 8)

def MayWrite (g : Guest) (a : Address) : Prop :=
  a.toNat % 8 = 0 ∧ (Fits g.layout.spaceRegion a 8 ∨ Fits g.layout.seenRegion a 8 ∨
    Fits (localStack .linuxRV g.stack) a 8)

def TextGrant (g : Guest) (t : RAMMachine) (base : Address) (code : Linked.Code) : Prop :=
  ∀ i ∈ code.starts,
    InitialFetchGranules (liveMapping g t) t (addr base i) (halfword code i) (halfword code (i+2))

/-- The complete RV64 register file supplies values for every saved GPR.
Sail represents the register file by a partial dependent map, so the modeled
call requires bindings for the callee-saved registers it spills on entry.
Their values are arbitrary and may be private. -/
def SavedRegistersPresent (m : RAMMachine) : Prop :=
  ∀ r ∈ [Register.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27],
    ∃ v : RegisterType r, m.regs.get? r = some v

structure Loaded (l : Load .linuxRV) (g : Guest) : Prop where
  identity : Linked.identity l
  geom : Geometry l g.layout g.stack
  borrow : Borrowed l g.layout g.stack g.outside
  valid : ValidInput (entryBytes g) g.layout.space.base.toNat g.layout.packet.base.toNat
  atPC : g.machine.regs.get? .PC = some l.actualEntry
  atLink : g.machine.regs.get? .x1 = some (retPC l)
  atStack : g.machine.regs.get? .x2 = some g.stack
  stateArg : g.machine.regs.get? .x10 = some g.layout.space.base
  pnArg : g.machine.regs.get? .x11 = some g.layout.packet.base
  seenArg : g.machine.regs.get? .x12 = some g.layout.seen.base
  savedRegisters : SavedRegistersPresent g.machine
  mode : g.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ x : Address, g.machine.regs.get? .mstatus = some x ∧ _get_Mstatus_MPRV x = 0#1
  misa : g.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : g.machine.regs.get? .senvcfg = some 0#64
  machineConfig : g.machine.regs.get? .menvcfg = some 0#64
  translationMode : ∀ t, CallFrame g t → ∃ mode, (LeanRV64D.Functions.translationMode .User).run t = .ok mode t
  entryAligned : l.actualEntry.toNat % 4 = 0
  returnAligned : (retPC l).toNat % 2 = 0
  returnExecutable : g.mapping.executable (retPC l)
  callerText : ∀ i < Linked.callerRV.length,
    liveByte g g.machine (addr (Linked.callerStart l) i) = Linked.callerRV[i]!.toBitVec
  recvText : ∀ t, CallFrame g t → TextGrant g t l.actualEntry Linked.recvRV
  insertText : ∀ t, CallFrame g t → TextGrant g t (Linked.insertEntry l) Linked.insertRV
  removeText : ∀ t, CallFrame g t → TextGrant g t (Linked.removeEntry l) Linked.removeRV
  dataRead : ∀ t, CallFrame g t → ∀ a, MayRead g a → ReadGrant g t a
  dataWrite : ∀ t, CallFrame g t → ∀ a, MayWrite g a → OrdinaryWordWrite t a (g.physicalAt a)
  physicalWrite : ∀ a, MayWrite g a → ∀ j < 8, g.physicalAt (addr a j) = addr (g.physicalAt a) j
  writableUnprotected : ∀ a, MayWrite g a → ∀ j < 8, ¬ g.protectedRAM (addr (g.physicalAt a) j).toNat
  writableNoSynonym : ∀ a, MayWrite g a → ∀ i, ∀ j < 8,
    g.physicalAt i = addr (g.physicalAt a) j → i = addr a j

def Volatile (r : Register) : Prop :=
  ScratchRegister r ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 ∨ r = .x31

def model : Model .linuxRV where
  State := Guest
  layout := Guest.layout
  outside := Guest.outside
  stack := Guest.stack
  byte := fun g => liveByte g g.machine
  status := fun g => (g.machine.regs.get? .x10).getD 0
  entry := Loaded
  run := fun l s es cs t => ∃ actual, t = {s with machine := actual} ∧
    Executes l s s.machine es cs actual
  abi := fun l s t => t.machine.regs.get? .PC = some (retPC l) ∧
    ∀ r, ¬ Volatile r → t.machine.regs.get? r = s.machine.regs.get? r
  stable := fun s t => CallFrame s t.machine

end Quic.RecvPN.RISCV64
