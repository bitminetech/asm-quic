import Expected.QuicOnStreamWriteRISCV64Children
import Expected.QuicOnStreamWriteLayout

noncomputable section
namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

open Quic.RISCV64.WordRAM

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

def volatileReg (r : Register) := ScratchRegister r ∨ r = .x31

def platformReg (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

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

def slotFootprint (a : Invocation) (i : Nat) : Prop :=
  lookupFootprint a i ∨ ∃ v, ((a.b.lookupBuffers .linuxRV).frame .linuxRV).Contains v ∧
    i = (a.physical v).toNat

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls a.b
  located : Located load a.calls a.b
  geometry : Geometry .linuxRV a.b
  input : Agrees a.b (mappedBytesView a.physical a.initial) a.x
  pc : a.initial.regs.get? .PC = some a.b.entry
  stack : a.initial.regs.get? .x2 = some a.b.sp
  returning : a.initial.regs.get? .x1 = some a.b.ret
  event : a.initial.regs.get? .x10 = some a.b.event
  state : a.initial.regs.get? .x11 = some a.b.state
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
    .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31], (a.initial.regs.get? r).isSome
  incoming : callerBinding load a.b (mappedRead a.physical a.initial)
    (fun v n => ∀ i < n, (mapping a a.initial).executable (v + BitVec.ofNat 64 i))
  aligned : ∀ r ∈ a.b.images .linuxRV, r.base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access a.b.ret 0 = 0#1
  wrapper : readsImage (mappedRead a.physical a.initial) a.b.entry (fetchImage .linuxRV)
  lookup : lookupLoaded .linuxRV a.b (mappedRead a.physical a.initial)
  site : StreamResetLocal.Registered.Site (a.b.resetBuffers .linuxRV) a.calls.drop
    (mappedRead a.physical a.initial)
  receiver : StreamDrop.Registered.Window ((a.b.resetBuffers .linuxRV).drop .linuxRV)
    a.calls.nested.receiver (mappedRead a.physical a.initial)
  reset : readsImage (mappedRead a.physical a.initial) a.b.reset (StreamResetLocal.Registered.image .linuxRV)
  drop : readsImage (mappedRead a.physical a.initial) a.b.drop (StreamDrop.Registered.fetchImage .linuxRV)
  receive : readsImage (mappedRead a.physical a.initial) a.calls.nested.receiver.actualEntry
    (StreamDropRx.Registered.fetchImage .linuxRV)
  release : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.b.release + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  copy : ∀ i < Quic.Copy.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.b.copy + BitVec.ofNat 64 i) =
      Quic.Copy.RISCV64.imageBytes[i]!
  alloc : ∀ i < Quic.HeapAlloc.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.b.alloc + BitVec.ofNat 64 i) =
      Quic.HeapAlloc.RISCV64.imageBytes[i]!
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
  slotPlatform : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) (slotFootprint a)
    (Lookup.RVBody.scope (a.b.lookupBuffers .linuxRV))
  slotStore : ∀ s, PlatformFrame a s → StableWordRAM s (slotFootprint a)
  byteStores : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 1 →
    OrdinaryByteWrite s v (a.physical v)
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ rvSites,
    InitialFetchGranules (mapping a s) s (a.b.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))
  lookupFetch : ∀ s, PlatformFrame a s → ∀ off ∈ (Lookup.Linked.offsets .linuxRV .stream),
    InitialFetchGranules (mapping a s) s (a.b.lookup + BitVec.ofNat 64 off)
      (Quic.Lookup.RVBody.halfword .stream off) (Quic.Lookup.RVBody.halfword .stream (off + 2))
  slotFetch : ∀ s, PlatformFrame a s → ∀ off ∈ (Slot.Registered.retireSites .linuxRV).map Prod.fst,
    InitialFetchGranules (mapping a s) s (a.b.slot + BitVec.ofNat 64 off)
      (Quic.Slot.RISCV64.imageHalf off) (Quic.Slot.RISCV64.imageHalf (off + 2))
  allocFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.HeapAlloc.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.alloc + BitVec.ofNat 64 off)
      (Quic.HeapAlloc.RISCV64.halfword off) (Quic.HeapAlloc.RISCV64.halfword (off + 2))
  copyFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.Copy.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.copy + BitVec.ofNat 64 off)
      (Quic.Copy.RISCV64.halfword off) (Quic.Copy.RISCV64.halfword (off + 2))
  resetFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamResetLocal.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.reset + BitVec.ofNat 64 off)
      (Quic.StreamResetLocal.RISCV64.halfword off) (Quic.StreamResetLocal.RISCV64.halfword (off + 2))
  dropFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamDrop.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.drop + BitVec.ofNat 64 off)
      (Quic.StreamDrop.RISCV64.halfword off) (Quic.StreamDrop.RISCV64.halfword (off + 2))
  receiveFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamDropRx.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.calls.nested.receiver.actualEntry + BitVec.ofNat 64 off)
      (Quic.StreamDropRx.RISCV64.halfword off) (Quic.StreamDropRx.RISCV64.halfword (off + 2))
  releaseFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.release + BitVec.ofNat 64 off)
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))

end Quic.OnStreamWrite.RISCV64
