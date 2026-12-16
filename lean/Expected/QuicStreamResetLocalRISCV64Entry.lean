import Models.RISCV64Resident
import Expected.QuicStreamResetLocalRISCV64Machine
import Expected.QuicStreamResetLocalContract

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  callee : Load .linuxRV
  heapLoad : Load .linuxRV
  args : Buffers
  physical : Address → Address
  footprint : Nat → Prop
  input : Input (mappedBytesView physical initial) args

abbrev buffers (a : Invocation) := a.args

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

/-- The RV64 ABI permits t6 (x31), used here for wide masks. -/
def LocalScratch (r : Register) := ScratchRegister r ∨ r = .x31

structure Stable (footprint : Nat → Prop) (s t : RAMMachine) : Prop where
  regs : ∀ r, ¬ LocalScratch r → s.regs.get? r = t.regs.get? r
  ram : ∀ i, footprint i → s.mem[i]? = t.mem[i]?
  retains : RetainsRAM s t

def CallFrame (a : Invocation) (s : RAMMachine) : Prop :=
  Stable a.footprint (put (put a.initial .x1 (reg s .x1)) .x2 (reg s .x2)) s

def canRead (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside p.errorRegion v n ∨ inside (p.stackRead .linuxRV) v n)

def canWrite (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside p.stackWrite v n)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  sp : a.initial.regs.get? .x2 = some (buffers a).sp
  arg0 : a.initial.regs.get? .x10 = some (buffers a).state
  arg1 : a.initial.regs.get? .x11 = some (buffers a).offset
  arg2 : a.initial.regs.get? .x12 = some (buffers a).error
  ret : (buffers a).ret = continuation load
  pc : a.initial.regs.get? .PC = some load.actualEntry
  returning : a.initial.regs.get? .x1 = some (continuation load)
  link : Links load a.callee a.heapLoad (buffers a)
  incoming : callerBinding load (buffers a) (mappedRead a.physical a.initial)
  geometry : Geometry .linuxRV (buffers a)
  stackAligned : (buffers a).sp.toNat % 16 = 0
  codeAligned : load.actualEntry.toNat % 4 = 0 ∧ a.callee.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation load) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical a.initial) load.actualEntry (image .linuxRV)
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

end Quic.StreamResetLocal.RISCV64
