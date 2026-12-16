import Models.RISCV64Resident
import Expected.QuicHandshakeCompleteRISCV64Local
import Expected.QuicHandshakeCompleteInput

noncomputable section

namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  extent : Nat
  physical : Address → Address
  footprint : Nat → Prop
  input : Input (mappedBytesView physical initial)
    ⟨caller.actualEntry, reg initial .x10, reg initial .x11,
      reg initial .x2, reg initial .x1, extent⟩

def buffers (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, reg s .x10, reg s .x11,
   reg s .x2, reg s .x1, a.extent⟩

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

def volatileReg (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x1,.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
    .x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

structure CallFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ volatileReg r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

def canRead (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.ram v n ∨ inside p.input v n ∨ inside (p.stackRead .linuxRV) v n)

def canWrite (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.ram v n ∨ inside (p.stackWrite .linuxRV) v n)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  pc : a.initial.regs.get? .PC = some load.actualEntry
  returning : a.initial.regs.get? .x1 = some (continuation load)
  registers : ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    (a.initial.regs.get? r).isSome
  incoming : callerBinding load (buffers a) (mappedRead a.physical a.initial)
  geometry : Geometry .linuxRV (buffers a)
  stackAligned : (buffers a).sp.toNat % 16 = 0
  codeAligned : load.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation load) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical a.initial) load.actualEntry (fetchImage .linuxRV)
  codeProtected : ∀ v, ((buffers a).code .linuxRV).Contains v →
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

end Quic.HandshakeComplete.Machine.RISCV64
