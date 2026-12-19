import Expected.QuicRecordSentRISCV64Children
import Expected.QuicRecordSentLayout

noncomputable section
namespace Quic.RecordSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

open Quic.RISCV64.WordRAM

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

def volatileReg (r : Register) :=
  ScratchRegister r ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 ∨ r = .x31

def platformReg (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

structure PlatformFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

def canRead (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.input v n ∨ inside b.arena v n ∨ inside (b.stack .linuxRV) v n)

def canWrite (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.arena v n ∨ inside (b.scratch .linuxRV) v n)

def lookupFootprint (a : Invocation) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ v, i = (a.physical v).toNat ∧ a.b.arena.Contains v

def leafScope (a : Invocation) (v : Address) (n : Nat)
    (op : MemoryAccessType mem_payload) : Prop :=
  (op = .Load .Data ∧ (inside ⟨a.b.conn a.x + 2192,32⟩ v n ∨
    inside ⟨a.b.request + 16,8⟩ v n)) ∨
  (op = .InstructionFetch () ∧
    (inside ⟨a.b.record,44⟩ v n ∨ inside ⟨a.b.space,22⟩ v n))

open Quic.SetLossTimer.RFC9002.RISCV64 (ABIExecutionAccess PhysicalAccess readSavedRegister)

/-- The runtime supplies physical mappings, instruction access and stable
    storage at the actual nested entry, for every resident state satisfying
    the timer calling convention. -/
def TimerPlatform (a : Invocation) : Prop :=
  let sp := a.b.childSP .linuxRV
  let conn := a.b.conn a.x
  let clock := a.b.state + 208
  ∀ s : RAMMachine, PlatformFrame a s →
    s.regs.get? .PC = some a.calls.timer.base → s.regs.get? .x2 = some sp →
    s.regs.get? .x1 = some a.calls.timer.ret →
    s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    (∀ i : Fin 5, ∃ v, readSavedRegister s i = some v) →
    let cfg := SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) conn clock
    ∃ access : ABIExecutionAccess a.calls.timer.base sp conn clock cfg s,
      PhysicalAccess access (a.physical (conn + SetLossTimer.lossTimerOffset))
        (fun i => ∃ j < 64, i = (a.physical (sp - 64 + BitVec.ofNat 64 j)).toNat)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry .linuxRV a.b
  input : Agrees a.b (mappedBytesView a.physical a.initial) a.x
  pc : a.initial.regs.get? .PC = some a.b.entry
  stack : a.initial.regs.get? .x2 = some a.b.sp
  returning : a.initial.regs.get? .x1 = some a.b.ret
  state : a.initial.regs.get? .x10 = some a.b.state
  request : a.initial.regs.get? .x11 = some a.b.request
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
    .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31], (a.initial.regs.get? r).isSome
  incoming : callerBinding load a.b (mappedRead a.physical a.initial)
    (fun v n => ∀ i < n, (mapping a a.initial).executable (v + BitVec.ofNat 64 i))
  aligned : ∀ r ∈ a.b.images .linuxRV, r.base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access a.b.ret 0 = 0#1
  wrapper : readsImage (mappedRead a.physical a.initial) a.b.entry (fetchImage .linuxRV)
  timerBinding : SetLossTimer.RFC9002.Registered.Binding a.calls.timer
    (mappedRead a.physical a.initial) (fun _ => True)
  timerAccess : TimerPlatform a
  backed : ∀ v, a.b.arena.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome
  copy : ∀ i < Quic.Copy.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.b.copy + BitVec.ofNat 64 i) =
      Quic.Copy.RISCV64.imageBytes[i]!
  protectedCode : ∀ v, Executable .linuxRV a.b v ∨ a.b.input.Contains v →
    a.footprint (a.physical v).toNat
  live : ∀ s, PlatformFrame a s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, (∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r) →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  writeInjective : ∀ v q n, canWrite a.b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, canWrite a.b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, canWrite a.b v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  reads : ∀ s, PlatformFrame a s → ∀ v n, canRead a.b v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, PlatformFrame a s → ∀ v n, canWrite a.b v n →
    StoreGrant s v (a.physical v) n
  words : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 8 → OrdinaryWordWrite s v (a.physical v)
  leafPlatform : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) (lookupFootprint a) (leafScope a)
  leafStore : ∀ s, PlatformFrame a s → StableWordRAM s (lookupFootprint a)
  byteStores : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 1 →
    OrdinaryByteWrite s v (a.physical v)
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ rvSites,
    InitialFetchGranules (mapping a s) s (a.b.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))
  recordFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.RecordAt.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.record + BitVec.ofNat 64 off)
      (Quic.RecordAt.RISCV64.imageHalf off) (Quic.RecordAt.RISCV64.highHalf (mapping a s) a.b.record off)
  terminalPadding : mappedBytes (mapping a a.initial) (a.b.record + 42) 2 = 0x0013
  spaceFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.Space.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.space + BitVec.ofNat 64 off)
      (Quic.Space.RISCV64.imageHalf off) (Quic.Space.RISCV64.imageHalf (off + 2))
  copyFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.Copy.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.copy + BitVec.ofNat 64 off)
      (Quic.Copy.RISCV64.halfword off) (Quic.Copy.RISCV64.halfword (off + 2))

end Quic.RecordSent.RISCV64
