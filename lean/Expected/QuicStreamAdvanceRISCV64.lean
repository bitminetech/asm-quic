import Models.RISCV64Resident
import Expected.QuicStreamAdvanceContract
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

def halfword (off : Nat) : BitVec 16 :=
  let text := fetchImage .linuxRV
  text[off + 1]!.toBitVec ++ text[off]!.toBitVec

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 2 => [(.write, reg s .x2 + 40, 8)]
    | 4 => [(.read, reg s .x11, 8)]
    | 10 => [(.write, reg s .x2, 8)]
    | 12 => [(.write, reg s .x2 + 8, 8)]
    | 14 => [(.read, reg s .x2 + 8, 8)]
    | 16 => [(.read, reg s .x5 + 200, 1)]
    | 24 => [(.read, reg s .x5 + 208, 8)]
    | 28 => [(.read, reg s .x5 + 216, 8)]
    | 32 => [(.read, reg s .x5 + 112, 8)]
    | 46 => [(.write, reg s .x5 + 112, 8)]
    | 56 => [(.write, reg s .x2 + 16, 8)]
    | 58 => [(.write, reg s .x2 + 24, 8)]
    | 68 => [(.read, reg s .x2 + 8, 8)]
    | 70 => [(.read, reg s .x5 + 72, 8)]
    | 78 => [(.read, reg s .x2, 8)]
    | 84 => [(.read, reg s .x7 + 8, 8)]
    | 88 => [(.read, reg s .x5 + 88, 8)]
    | 94 => [(.read, reg s .x5 + 112, 8)]
    | 102 => [(.write, reg s .x5 + 88, 8)]
    | 106 => [(.read, reg s .x7, 8)]
    | 110 => [(.write, reg s .x5 + 72, 8)]
    | 118 => [(.write, reg s .x5 + 80, 8)]
    | 122 => [(.write, reg s .x2 + 16, 8)]
    | 132 => [(.read, reg s .x5 + 200, 8)]
    | 140 => [(.read, reg s .x5 + 112, 8)]
    | 144 => [(.read, reg s .x5 + 96, 8)]
    | 152 => [(.read, reg s .x5 + 48, 8)]
    | 160 => [(.write, reg s .x5 + 48, 8)]
    | 166 => [(.read, reg s .x2 + 40, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_ADDI16SP imm => execute_C_ADDI16SP imm
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def retire : SailM Bool :=
  retireFetched (fun inst => Quic.HeapFree.RISCV64.executeLeaf (expand inst))

inductive Steps (wrapper callee : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Steps wrapper callee [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : Steps wrapper callee events u t) :
      Steps wrapper callee (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t
  | callee {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ Quic.HeapFree.RISCV64.sites)
      (pc : s.regs.get? .PC = some (callee + BitVec.ofNat 64 off))
      (executed : Quic.HeapFree.RISCV64.retire.run s = .ok true u)
      (tail : Steps wrapper callee events u t) :
      Steps wrapper callee
        (Quic.HeapFree.RISCV64.observe (callee + BitVec.ofNat 64 off) off s :: events) s t

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  callee : Load .linuxRV
  extent : Nat
  physical : Address → Address
  footprint : Nat → Prop
  input : Input (mappedBytesView physical initial)
    ⟨caller.actualEntry, callee.actualEntry, reg initial .x10, reg initial .x11,
      reg initial .x2, reg initial .x1, extent⟩

def buffers (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, a.callee.actualEntry, reg s .x10, reg s .x11,
   reg s .x2, reg s .x1, a.extent⟩

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩

def CallFrame (a : Invocation) (s : RAMMachine) : Prop :=
  ResidentFrame a.footprint (put (put a.initial .x1 (reg s .x1)) .x2 (reg s .x2)) s

def canRead (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside (p.stackRead .linuxRV) v n)

def canWrite (p : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside p.stateRegion v n ∨ inside (p.stackWrite .linuxRV) v n)

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  pc : a.initial.regs.get? .PC = some load.actualEntry
  returning : a.initial.regs.get? .x1 = some (continuation load)
  registers : ∀ r ∈ [.x2, .x10, .x11],
    (a.initial.regs.get? r).isSome
  link : releaseLoad load a.callee
  incoming : callerBinding load (buffers a) (mappedRead a.physical a.initial)
  geometry : Geometry .linuxRV (buffers a)
  stackAligned : (buffers a).sp.toNat % 16 = 0
  codeAligned : load.actualEntry.toNat % 4 = 0 ∧ a.callee.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation load) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical a.initial) load.actualEntry (fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.callee.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  codeProtected : ∀ v, ((buffers a).code .linuxRV).Contains v ∨
    ((buffers a).callee .linuxRV).Contains v →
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
    let pc := a.callee.actualEntry + BitVec.ofNat 64 off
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

end Quic.StreamAdvance.RISCV64
