import Expected.QuicStreamFreeRISCV64Engine
import Expected.QuicStreamFreeMachine

noncomputable section

namespace Quic.StreamFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  extent : Nat
  physical : Address → Address
  footprint : Nat → Prop
  input : Resources (mappedBytesView physical initial)
    ⟨caller.actualEntry, calls.send.actualEntry, calls.conn.actualEntry,
      calls.index.actualEntry, calls.slot.actualEntry, reg initial .x10, reg initial .x11,
      reg initial .x2, reg initial .x1, extent⟩

def buffers (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, a.calls.send.actualEntry, a.calls.conn.actualEntry,
    a.calls.index.actualEntry, a.calls.slot.actualEntry, reg s .x10, reg s .x11,
   reg s .x2, reg s .x1, a.extent⟩

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

open Quic.RISCV64.WordRAM

def volatileReg (r : Register) : Prop :=
  ScratchRegister r ∨ r = .x31

def duringCall (r : Register) : Prop :=
  volatileReg r ∨ r = .x1 ∨ r = .x2 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x25

structure CallFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

def lookupOutput (a : Invocation) := (buffers a).sp - 24

/-- Each lookup borrows two readable words. Only the separate eight-byte
    stack output may change during the leaf call. -/
def protectedExceptOutput (a : Invocation) (i : Nat) : Prop :=
  ∀ j < 8, i ≠ (a.physical (lookupOutput a) + BitVec.ofNat 64 j).toNat

def lookupScope (a : Invocation) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .InstructionFetch () ∧ (n = 2 ∨ n = 4) ∧
    ∃ r ∈ (buffers a).images .linuxRV, r.Contains v ∨ r.Contains (v - 2)) ∨
  (access = .Load .Data ∧ n = 8 ∧
    (inside (buffers a).stateRegion v n ∨ v = (buffers a).sp - 32))

def canRead (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside (p.stackRead .linuxRV) v n)

def canWrite (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside (p.stackWrite .linuxRV) v n)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  pc : a.initial.regs.get? .PC = some load.actualEntry
  returning : a.initial.regs.get? .x1 = some (continuation load)
  registers : ∀ r ∈ [.x2, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27],
    (a.initial.regs.get? r).isSome
  link : Resolved load a.calls
  incoming : callerBinding load (buffers a) (mappedRead a.physical a.initial)
    (fun v n => ∀ i < n, (mapping a a.initial).executable (v + BitVec.ofNat 64 i))
  geometry : Geometry .linuxRV (buffers a)
  stackAligned : (buffers a).sp.toNat % 16 = 0
  codeAligned : load.actualEntry.toNat % 4 = 0 ∧ a.calls.send.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation load) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical a.initial) load.actualEntry (fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.calls.send.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  codeProtected : ∀ r ∈ (buffers a).images .linuxRV, ∀ v, r.Contains v →
    a.footprint (a.physical v).toNat
  live : ∀ s, CallFrame a s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, CallFrame a s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  wrapperFetch : ∀ s, CallFrame a s → ∀ off ∈ rvSites,
    let pc := load.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (halfword off) (halfword (off + 2))
  calleeFetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    let pc := a.calls.send.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))
  writeInjective : ∀ v q n, canWrite (buffers a) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, canWrite (buffers a) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, canWrite (buffers a) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, CallFrame a s → ∀ v n, canRead (buffers a) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, CallFrame a s → ∀ v n, canWrite (buffers a) v n →
    StoreGrant s v (a.physical v) n

  lookupPlatform : ∀ s, CallFrame a s →
    StableOrdinaryRAM s (mapping a s) (protectedExceptOutput a) (lookupScope a)
  wordPlatform : ∀ s, CallFrame a s → StableWordRAM s (protectedExceptOutput a)
  lookupStore : ∀ s, CallFrame a s →
    OrdinaryWordWrite s (lookupOutput a) (a.physical (lookupOutput a))
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  connAligned : a.calls.conn.actualEntry.toNat % 4 = 0
  connFetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.ConnAt.RISCV64.offsets,
    let pc := a.calls.conn.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.ConnAt.RISCV64.imageHalf off) (Quic.ConnAt.RISCV64.imageHalf (off + 2))
  indexAligned : a.calls.index.actualEntry.toNat % 4 = 0
  indexFetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.StreamIndex.RISCV64.offsets,
    let pc := a.calls.index.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.StreamIndex.RISCV64.imageHalf off) (Quic.StreamIndex.RISCV64.imageHalf (off + 2))
  slotAligned : a.calls.slot.actualEntry.toNat % 4 = 0
  slotFetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.StreamAt.RISCV64.offsets,
    let pc := a.calls.slot.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.StreamAt.RISCV64.imageHalf off) (Quic.StreamAt.RISCV64.imageHalf (off + 2))

def check (a : Invocation) (k : Part) (s : RAMMachine) : Prop :=
  match k with
  | .wrapper => True
  | .heap => s.regs.get? .PC = some a.calls.send.actualEntry →
    ∃ child : Quic.HeapFree.RISCV64.Invocation,
    child.initial = s ∧ child.extent = a.extent ∧
    child.physical = a.physical ∧ child.footprint = a.footprint ∧
    (Quic.HeapFree.RISCV64.LoadedEntry a.calls.send child ∨
      Quic.HeapFree.RISCV64.LoadedEntry a.calls.receive child)
  | .conn => s.regs.get? .PC = some a.calls.conn.actualEntry →
    ∃ child : Quic.ConnAt.RISCV64.State, child.machine = s ∧
      child.context.mapping = mapping a s ∧
      child.context.p.physical = a.physical (lookupOutput a) ∧
      Quic.ConnAt.RISCV64.Entry a.calls.conn child
  | .index => s.regs.get? .PC = some a.calls.index.actualEntry →
    ∃ child : Quic.StreamIndex.RISCV64.State, child.machine = s ∧
      child.context.mapping = mapping a s ∧
      child.context.p.physical = a.physical (lookupOutput a) ∧
      Quic.StreamIndex.RISCV64.Entry a.calls.index child
  | .slot => s.regs.get? .PC = some a.calls.slot.actualEntry →
    ∃ child : Quic.StreamAt.RISCV64.State, child.machine = s ∧
      child.context.mapping = mapping a s ∧
      child.context.p.physical = a.physical (lookupOutput a) ∧
      Quic.StreamAt.RISCV64.Entry a.calls.slot child

def machine : Machine .linuxRV Invocation RAMMachine where
  cpu := engine
  initial a := a.initial
  buffers := buffers
  entry := Loaded
  check := check
  memory a := mappedBytesView a.physical
  input a := a.input
  status s := reg s .x10
  abi l a r := r.regs.get? .PC = some (continuation l) ∧
    (∀ j, ¬ volatileReg j → a.initial.regs.get? j = r.regs.get? j) ∧
    (∀ i, a.footprint i → a.initial.mem[i]? = r.mem[i]?) ∧ RetainsRAM a.initial r

def LinuxExpected : Prop := Equal (requirements machine.model)

end Quic.StreamFree.RISCV64
