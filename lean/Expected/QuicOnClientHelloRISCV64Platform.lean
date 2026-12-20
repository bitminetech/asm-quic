import Models.RISCV64WordRAM
import Models.RISCV64StableRAM
import Expected.QuicOnClientHelloRISCV64Engine
import Expected.QuicOnClientHelloRegions

noncomputable section
namespace Quic.OnClientHello.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered
open Quic.TPRead.Registered (Valid readsImage context)

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  b : Buffers
  physical : Address → Address
  executable : Address → Prop
  readable : Address → Prop
  footprint : Nat → Prop

open Quic.RISCV64.WordRAM

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, a.executable, a.readable⟩

def volatileReg (r : Register) := ScratchRegister r ∨ r = .x31 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30

def platformReg (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

structure PlatformFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

def canRead (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.record v n ∨ inside b.input v n ∨ inside (b.stack .linuxRV) v n ∨ inside b.staging v n ∨
    inside b.session v n)

def canWrite (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.record v n ∨ inside (b.scratch .linuxRV) v n ∨ inside b.staging v n ∨
    inside b.session v n)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry .linuxRV a.b
  pc : a.initial.regs.get? .PC = some a.b.entry
  stack : a.initial.regs.get? .x2 = some a.b.sp
  returning : a.initial.regs.get? .x1 = some a.b.ret
  start : a.initial.regs.get? .x10 = some a.b.start
  stop : a.initial.regs.get? .x11 = some a.b.stop
  connection : a.initial.regs.get? .x9 = some a.b.connection
  stateBase : a.initial.regs.get? .x25 = some a.b.stateBase
  tls : a.initial.regs.get? .x18 = some a.b.tls
  work : a.initial.regs.get? .x26 = some a.b.work
  server : (context (view (mappedBytesView a.physical a.initial) a.b.connection)).server = true
  valid : Valid (view (mappedBytesView a.physical a.initial) a.b.connection)
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27], (a.initial.regs.get? r).isSome
  incoming : callerBinding load a.b (mappedRead a.physical a.initial)
    (fun v n => ∀ i < n, (mapping a a.initial).executable (v + BitVec.ofNat 64 i))
  aligned : a.b.entry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access a.b.ret 0 = 0#1
  wrapper : readsImage (mappedRead a.physical a.initial) a.b.entry (fetchImage .linuxRV)
  executable : ∀ v, Executable .linuxRV a.b v → a.executable v
  readable : ∀ v, Readable .linuxRV a.b v → a.readable v
  protectedCode : ∀ v, Executable .linuxRV a.b v ∨ a.b.input.Contains v →
    a.footprint (a.physical v).toNat
  live : ∀ s, PlatformFrame a s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s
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
  byteStores : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 1 →
    OrdinaryByteWrite s v (a.physical v)
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ rvSites,
    InitialFetchGranules (mapping a s) s (a.b.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))

end Quic.OnClientHello.RISCV64
