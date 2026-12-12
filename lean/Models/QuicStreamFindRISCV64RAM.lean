import Models.QuicStreamFindRISCV64
import Models.RISCV64WordRAM
import Reference.QuicStreamFind

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def Scratch (r : Register) : Prop :=
  r = .PC ∨ r = .nextPC ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨
  r = .x10 ∨ r = .x12 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30

def ControlsAgree (s t : RAMMachine) : Prop :=
  ∀ r, ¬ Scratch r → s.regs.get? r = t.regs.get? r

def Frame (footprint : Nat → Prop) (s t : RAMMachine) : Prop :=
  ControlsAgree s t ∧ ∀ i, footprint i → s.mem[i]? = t.mem[i]?

/-- Platform contract for the leaf's immutable mappings and ordinary RAM.
The protected physical region includes the address-translation data and all
bytes backing the input and code grants. The output must not alias any byte
in that region. The OS establishes these grants and excludes concurrent
mutation for the duration of the call. -/
structure StableRAM (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  read : ∀ {s t address width access}, Frame footprint s t →
    scope address width access → OrdinaryRead mapping s address width access →
    OrdinaryRead mapping t address width access
  transformLoad : ∀ {s t address}, ControlsAgree s t →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run t =
      .ok (.Virtaddr address) t
  userMode : ∀ {s t mode}, ControlsAgree s t →
    (translationMode .User).run s = .ok mode s →
    (translationMode .User).run t = .ok mode t
  write : ∀ {s t address physical}, Frame footprint s t →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite t address physical

def siteHalf (offset : Nat) : BitVec 16 :=
  ((fetchImage .linuxRV)[offset + 1]!).toBitVec ++ ((fetchImage .linuxRV)[offset]!).toBitVec

def Encoding.fetchResult : Encoding → FetchResult
  | .full word => .F_Base word
  | .compressed half => .F_RVC half

def Encoding.width : Encoding → Nat
  | .full _ => 4
  | .compressed _ => 2

structure Environment where
  entry : RAMMachine
  base : Address
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableRAM mapping footprint scope
  status : BitVec 64
  mode : SATPMode
  mstatus : entry.regs.get? .mstatus = some status
  mprv : _get_Mstatus_MPRV status = 0#1
  user : entry.regs.get? .cur_privilege = some .User
  modeSet : (translationMode .User).run entry = .ok mode entry
  misa : entry.regs.get? .misa = some 0x800000000014112d#64
  senvcfg : entry.regs.get? .senvcfg = some 0#64
  menvcfg : entry.regs.get? .menvcfg = some 0#64
  aligned : base.toNat % 2 = 0
  code : ∀ row ∈ instructions,
    let pc := base + BitVec.ofNat 64 row.1
    InitialFetchGranules mapping entry pc (siteHalf row.1) (siteHalf (row.1 + 2))
  codeScope : ∀ row ∈ instructions,
    let pc := base + BitVec.ofNat 64 row.1
    scope pc 4 (.InstructionFetch ()) ∧ scope pc 2 (.InstructionFetch ()) ∧
      scope (pc + 2#64) 2 (.InstructionFetch ())

def Environment.pc (e : Environment) (offset : Nat) : Address :=
  e.base + BitVec.ofNat 64 offset

structure WordGrant (e : Environment) (address data : Address) : Prop where
  allowed : e.scope address 8 (.Load .Data)
  initial : OrdinaryRead e.mapping e.entry address 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run e.entry =
    .ok (.Virtaddr address) e.entry
  aligned : address.toNat % 8 = 0
  contents : mappedBytes e.mapping address 8 = data

structure Call where
  env : Environment
  state : Address
  headWord : Address
  queryWord : Address
  output : Address
  physical : Address
  resume : Address
  tableOffset : Address
  query : Address
  entryPC : env.entry.regs.get? .PC = some (env.pc 0)
  stateReg : env.entry.regs.get? .x10 = some state
  headReg : env.entry.regs.get? .x11 = some headWord
  queryReg : env.entry.regs.get? .x12 = some queryWord
  outputReg : env.entry.regs.get? .x13 = some output
  resumeReg : env.entry.regs.get? .x1 = some resume
  resumeAligned : Sail.BitVec.access resume 0 = 0#1
  tableGrant : WordGrant env (state + 928) tableOffset
  queryGrant : WordGrant env queryWord query
  outputGrant : Quic.RISCV64.WordRAM.OrdinaryWordWrite env.entry output physical
  outputAligned : output.toNat % 8 = 0
  separate : ∀ i, i < 8 → ¬ env.footprint (physical + BitVec.ofNat 64 i).toNat

def Call.slotAddress (c : Call) (index : Address) : Address :=
  c.state + StreamAt.result c.tableOffset index

abbrev Event := Nat × Option (Address × Nat) × Option (Address × Nat)

def idle (offset : Nat) : Event := (offset, none, none)
def reading (offset : Nat) (address : Address) : Event := (offset, some (address, 8), none)
def writing (offset : Nat) (address : Address) : Event := (offset, none, some (address, 8))

def observe (s : RAMMachine) (offset : Nat) : Event :=
  let read := match offset with
    | 0 => (s.regs.get? .x10).map (fun a => (a + 928, 8))
    | 4 => (s.regs.get? .x11).map (fun a => (a, 8))
    | 8 => (s.regs.get? .x12).map (fun a => (a, 8))
    | 30 => (s.regs.get? .x29).map (fun a => (a + 32, 8))
    | 38 => (s.regs.get? .x29).map (fun a => (a + 24, 8))
    | _ => none
  let write := if offset = 44 then (s.regs.get? .x13).map (fun a => (a, 8)) else none
  (offset, read, write)

def reads (events : List Event) : List (Address × Nat) :=
  events.flatMap fun e => e.2.1.toList

def writes (events : List Event) : List (Address × Nat) :=
  events.flatMap fun e => e.2.2.toList

inductive Retired (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | nil (s : RAMMachine) : Retired base s [] s
  | cons {s t u : RAMMachine} {offset : Nat} {tail : List Event} :
    s.regs.get? .PC = some (base + BitVec.ofNat 64 offset) →
    (retireFetched executeSite).run s = .ok true t →
    Retired base t tail u → Retired base s (observe s offset :: tail) u

/-- A complete call stops on its first arrival at the supplied continuation. -/
def Complete (base resume : Address) (s : RAMMachine) (path : List Event) (t : RAMMachine) : Prop :=
  Retired base s path t ∧ t.regs.get? .PC = some resume ∧
  ∀ event ∈ path, event.1 < 54 ∧ base + BitVec.ofNat 64 event.1 ≠ resume

end Quic.StreamFind.RISCV64
