import Expected.QuicLayoutRV
import Expected.QuicStateSizeContract
import Expected.QuicShellInitRISCV64

noncomputable section
namespace Quic.StateSize.RISCV64

open Quic.ShellSockaddr (Address TraceEvent Within Span Apart)
open Quic.Put24.Contract (Profile Load)
open Quic.StateSize.Registered hiding stackBase
open Quic.Layout.Registered (Observation)
open Quic.Baseline (Region Equal)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant savedRegs)

abbrev bytes := rvImage
abbrev offsets := rvSites
def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset+2)) 2


structure Context where
  entry : RAMMachine
  base : Address
  child : Load .linuxRV
  ctx : Address
  dest : Address
  stack : Address
  target : Address
  physical : Address → Address
  physicalStack : Address
  physicalCount : Address
  footprint : Nat → Prop
  executable : Address → Prop
  readable : Address → Prop
  writable : Address → Prop
  childFootprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop

def stackBase (c : Context) := c.stack - 160

def mapped (c : Context) (s : RAMMachine) (v : Address) :=
  (s.mem[(c.physical v).toNat]?).getD 0

def ram (c : Context) (s : RAMMachine) : LinuxMapping := ⟨mapped c s,c.executable,c.readable⟩
def Context.mapping (c : Context) := ram c c.entry
def cfg (c : Context) : Quic.Layout.Bytes :=
  fun i => UInt8.ofBitVec (mapped c c.entry (c.ctx + BitVec.ofNat 64 i))

def buffers (c : Context) : Buffers :=
  ⟨c.base,c.child.actualEntry,c.ctx,c.dest,c.stack,c.target⟩

def mutableRegs : List Register :=
  [.PC,.nextPC,.x1,.x2,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

def Stable (c : Context) (s : RAMMachine) :=
  (∀ reg ∉ mutableRegs, s.regs.get? reg = c.entry.regs.get? reg) ∧
  ∀ i, c.footprint i → s.mem[i]? = c.entry.mem[i]?

def subContext (c : Context) (t : RAMMachine) : Quic.Layout.RISCV64.Context :=
  ⟨t,c.child.actualEntry,c.ctx,stackBase c + 112,stackBase c + 128,c.physicalStack + 128,
    stackBase c,c.base + 56,ram c t,c.writable,c.childFootprint,c.scope⟩

def embedded (c : Context) (s : RAMMachine) : Quic.Layout.RISCV64.State :=
  ⟨subContext c s,s⟩

def Code (c : Context) := (buffers c).code .linuxRV
def Inner (c : Context) := (buffers c).child .linuxRV

structure Entry (c : Context) (n : Load .linuxRV) : Prop where
  geometry : Geometry .linuxRV (buffers c)
  dispatch : Bound n c.child (mapped c c.entry) ((c.entry.regs.get? .x5).getD 0)
  selected : c.entry.regs.get? .x5 = some n.actualEntry
  atBase : c.base = n.actualEntry
  returning : c.target = resume n
  alignedStack : (stackBase c).toNat % 8 = 0
  result : c.entry.regs.get? .x11 = some c.dest
  callerApart : ∀ r ∈ [(buffers c).stack .linuxRV,(buffers c).output], r.Disjoint (callerRegion n)
  pc : c.entry.regs.get? .PC = some c.base
  ctx : c.entry.regs.get? .x10 = some c.ctx
  sp : c.entry.regs.get? .x2 = some c.stack
  ra : c.entry.regs.get? .x1 = some c.target
  definedRegs : ∀ r ∈ savedRegs, ∃ v, c.entry.regs.get? r = some v
  stack : c.stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access c.target 0 = 0#1
  misa : c.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.entry.regs.get? .senvcfg = some 0#64
  machine : c.entry.regs.get? .menvcfg = some 0#64
  privilege : c.entry.regs.get? .cur_privilege = some .User
  aligned : c.base.toNat % 4 = 0
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (c.base + BitVec.ofNat 64 off) 0 = 0#1
  image : ∀ s, Stable c s → ∀ off ∈ offsets, InitialFetchGranules c.mapping s
    (c.base + BitVec.ofNat 64 off) (halfword off) (highHalf c.mapping c.base off)
  physicalFrame : Span c.physicalStack 160

  physicalOutput : Span c.physicalCount 8
  separated : Apart c.physicalCount 8 c.physicalStack 160
  stackSafe : ∀ p, Within c.physicalStack 160 p → ¬ c.footprint p.toNat
  countSafe : ∀ p, Within c.physicalCount 8 p → ¬ c.footprint p.toNat
  stackMap : ∀ i < 160, c.physical (stackBase c + BitVec.ofNat 64 i) = c.physicalStack + BitVec.ofNat 64 i
  resultMap : ∀ i < 8, c.physical (c.dest + BitVec.ofNat 64 i) = c.physicalCount + BitVec.ofNat 64 i
  uniqueStack : ∀ v, Within c.physicalStack 160 (c.physical v) → ((buffers c).scratch .linuxRV).Contains v
  uniqueResult : ∀ v, Within c.physicalCount 8 (c.physical v) → (buffers c).output.Contains v
  writeCount : ∀ t, Stable c t → OrdinaryWordWrite t c.dest c.physicalCount
  save : ∀ t, Stable c t → ∀ i : Nat, i + 8 ≤ 160 → i % 8 = 0 →
    OrdinaryWordWrite t (stackBase c + BitVec.ofNat 64 i) (c.physicalStack + BitVec.ofNat 64 i)
  restore : ∀ t, Stable c t → ∀ i : Nat, i + 8 ≤ 160 → i % 8 = 0 →
    ∀ v, Holds t (c.physicalStack + BitVec.ofNat 64 i) v →
      ReadGrant t (stackBase c + BitVec.ofNat 64 i) v
  layoutAligned : c.child.actualEntry.toNat % 4 = 0
  layoutAccess : ∀ i, i < (Quic.Layout.Registered.fetchImage .linuxRV).length →
    c.executable (c.child.actualEntry + BitVec.ofNat 64 i)
  configAccess : ∀ i, i < 192 → c.readable (c.ctx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 160 → c.readable (stackBase c + BitVec.ofNat 64 i)
  stackWritable : ∀ i, i < 160 → c.writable (stackBase c + BitVec.ofNat 64 i)
  resultWritable : ∀ i, i < 8 → c.writable (c.dest + BitVec.ofNat 64 i)
  codeExecutable : ∀ r ∈ [Code c,callerRegion n], ∀ v, r.Contains v → c.executable v
  platform : ∀ t, Stable c t → StableOrdinaryRAM t (ram c t) c.childFootprint c.scope
  wordPlatform : ∀ t, Stable c t → StableWordRAM t c.childFootprint
  childSafe : ∀ i, i < 32 → ¬ c.childFootprint (c.physicalStack + 128 + BitVec.ofNat 64 i).toNat
  mstatus : ∃ status : Address,
    c.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∀ t, Stable c t → ∃ m, (translationMode .User).run t = .ok m t
  childAligned : ∀ i ∈ Quic.Layout.RISCV64.offsets,
    Sail.BitVec.access (c.child.actualEntry + BitVec.ofNat 64 i) 0 = 0#1
  childScope : ∀ i ∈ Quic.Layout.RISCV64.offsets,
    let pc := c.child.actualEntry + BitVec.ofNat 64 i
    c.scope pc 4 (.InstructionFetch ()) ∧ c.scope pc 2 (.InstructionFetch ()) ∧
      c.scope (pc + 2) 2 (.InstructionFetch ())
  layoutCode : ∀ t, Stable c t → ∀ i ∈ Quic.Layout.RISCV64.offsets,
    InitialFetchGranules (ram c t) t (c.child.actualEntry + BitVec.ofNat 64 i)
      (Quic.Layout.RISCV64.imageHalf i) (Quic.Layout.RISCV64.imageHalf (i+2))
  words : ∀ t, Stable c t → ∀ v,
    (v = stackBase c + 112 ∨ v = stackBase c + 120 ∨
      ∃ i ∈ Quic.Layout.Registered.configOffsets, v = c.ctx + BitVec.ofNat 64 i) →
    c.scope v 8 (.Load .Data) ∧ OrdinaryRead (ram c t) t v 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  setup : Quic.Layout.Registered.LinkedCall .linuxRV c.child (mapped c c.entry)
    (fun address n => ∀ i, i < n → c.executable (address + BitVec.ofNat 64 i))
    ⟨stackBase c + 128,32⟩
def observeAt (base : Address) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  let off := (pc-base).toNat
  if 2 ≤ off ∧ off < 28 then
    pure (pc, none, some ((← s.regs.get? .x2) + BitVec.ofNat 64 (4*(off-2)), 8))

  else if 64 ≤ off ∧ off < 90 then
    pure (pc, some ((← s.regs.get? .x2) + BitVec.ofNat 64 (4*(off-64)), 8), none)
  else if off = 40 then pure (pc, none, some ((← s.regs.get? .x11), 8))
  else if off = 48 then pure (pc, none, some ((← s.regs.get? .x11) + 8, 8))
  else if off = 58 then pure (pc, some ((← s.regs.get? .x2) + 128, 8), none)
  else if off = 60 then pure (pc, none, some ((← s.regs.get? .x9), 8))
  else pure (pc, none, none)

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.target ∧ t.regs.get? .x2 = some c.stack ∧ Stable c t ∧
    t.regs.get? .x1 = c.entry.regs.get? .x1 ∧ t.regs.get? .x9 = c.entry.regs.get? .x9

inductive Fetched (base : Address) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u



def prePlan : List Site :=
  [⟨0, 4, .none⟩,
    ⟨2, 2, .stack true 0 8⟩,
    ⟨4, 4, .stack true 8 8⟩,
    ⟨6, 2, .stack true 16 8⟩,
    ⟨8, 4, .stack true 24 8⟩,
    ⟨10, 2, .stack true 32 8⟩,
    ⟨12, 4, .stack true 40 8⟩,
    ⟨14, 2, .stack true 48 8⟩,
    ⟨16, 4, .stack true 56 8⟩,
    ⟨18, 2, .stack true 64 8⟩,
    ⟨20, 4, .stack true 72 8⟩,
    ⟨22, 2, .stack true 80 8⟩,
    ⟨24, 4, .stack true 88 8⟩,
    ⟨26, 2, .stack true 96 8⟩,
    ⟨28, 4, .none⟩,
    ⟨30, 2, .none⟩,
    ⟨32, 4, .none⟩,
    ⟨36, 4, .none⟩,
    ⟨40, 4, .stack true 112 8⟩,
    ⟨44, 4, .none⟩,
    ⟨48, 4, .stack true 120 8⟩,
    ⟨52, 4, .none⟩]

def postPlan (ok : Bool) : List Site :=
  [⟨56, 4, .none⟩] ++
  (if ok then [⟨58, 2, .stack false 128 8⟩,
    ⟨60, 4, .output⟩] else []) ++
  [⟨64, 4, .stack false 0 8⟩,
    ⟨66, 2, .stack false 8 8⟩,
    ⟨68, 4, .stack false 16 8⟩,
    ⟨70, 2, .stack false 24 8⟩,
    ⟨72, 4, .stack false 32 8⟩,
    ⟨74, 2, .stack false 40 8⟩,
    ⟨76, 4, .stack false 48 8⟩,
    ⟨78, 2, .stack false 56 8⟩,
    ⟨80, 4, .stack false 64 8⟩,
    ⟨82, 2, .stack false 72 8⟩,
    ⟨84, 4, .stack false 80 8⟩,
    ⟨86, 2, .stack false 88 8⟩,
    ⟨88, 4, .stack false 96 8⟩,
    ⟨90, 2, .none⟩,
    ⟨92, 4, .none⟩]

def toObs (base : Address) (o : TraceEvent) : Observation :=
  let width := if (o.1-base).toNat % 4 = 0 then 4 else 2
  ⟨o.1,[⟨.fetch,o.1,width⟩],o.2.1.toList.map (fun (a,w) => ⟨.read,a,w⟩),
    o.2.2.toList.map (fun (a,w) => ⟨.write,a,w⟩)⟩

def Segment (base : Address) (s : RAMMachine) (dest : Address) (tr : List Observation) (t : RAMMachine) :=
  ∃ events, Fetched base s events t ∧ t.regs.get? .PC = some dest ∧
    (∀ o ∈ events, o.1 ≠ dest) ∧ tr = events.map (toObs base)

def registered : Model .linuxRV where
  child := Quic.Layout.RISCV64.registered
  Initial := Context
  Final := Context × RAMMachine
  entry := fun l c => Entry c l
  callee := Context.child
  buffers := fun _ c => buffers c
  config := cfg
  before := fun c v => (c.entry.mem[(c.physical v).toNat]?).map UInt8.ofBitVec
  after := fun t v => (t.2.mem[(t.1.physical v).toNat]?).map UInt8.ofBitVec
  code := prePlan
  finish := postPlan
  enter := fun _ c tr t => t.context = subContext c t.machine ∧ Segment c.base c.entry c.child.actualEntry tr t.machine
  leave := fun _ c s tr t => t.1 = c ∧ Segment c.base s.machine c.target tr t.2
  result := fun t => t.2.regs.get? .x10
  abi := fun _ c t => NormalReturn c t.2

def LinuxExpected : Prop := Equal registered.claim

end Quic.StateSize.RISCV64
