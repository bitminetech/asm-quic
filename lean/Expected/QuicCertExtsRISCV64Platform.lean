import Expected.QuicCertExtsRISCV64Engine
import Expected.QuicCertExtsLayout
import Expected.QuicCertExtsRISCV64Children

noncomputable section
namespace Quic.CertExts.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  callee : Calls .linuxRV
  b : Buffers
  physical : Address → Address
  footprint : Nat → Prop
  input : Input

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
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.input v n ∨ inside b.window v n ∨ inside (b.stack .linuxRV) v n)

def canWrite (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.answer v n ∨ inside (b.scratch .linuxRV) v n)

def protectedStage (a : Invocation) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ j < 16, i = (a.physical (a.b.slot .linuxRV j)).toNat

def protectedOID (a : Invocation) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ j < 16, i = (a.physical (a.b.slot .linuxRV (64+j))).toNat

def guest (a : Invocation) (s : RAMMachine) : Quic.DerNext.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,protectedStage a,a.b.base,
    a.b.stage .linuxRV,a.b.slot .linuxRV 16,a.b.childSP .linuxRV⟩

def policyGuest (a : Invocation) (s : RAMMachine) : Quic.ExtUnderstood.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,protectedOID a,a.b.slot .linuxRV 64,
    a.b.slot .linuxRV 72,a.b.slot .linuxRV 80,a.b.childSP .linuxRV⟩

structure Loaded (load : Load .linuxRV) (a : Invocation) : Prop where
  caller : a.caller = load
  link : Resolved load a.callee a.b
  geometry : Geometry .linuxRV a.b
  source : Source a.b (mappedBytesView a.physical a.initial) a.input
  pc : a.initial.regs.get? .PC = some a.b.entry
  stack : a.initial.regs.get? .x2 = some a.b.sp
  returning : a.initial.regs.get? .x1 = some a.b.ret
  base : a.initial.regs.get? .x10 = some a.b.base
  output : a.initial.regs.get? .x12 = some a.b.output
  span : a.initial.regs.get? .x11 = some a.b.span
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
    .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31], (a.initial.regs.get? r).isSome
  incoming : callerBinding load a.b (mappedRead a.physical a.initial)
    (fun v n => ∀ i < n, (mapping a a.initial).executable (v + BitVec.ofNat 64 i))
  aligned : ∀ r ∈ a.b.images .linuxRV, r.base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access a.b.ret 0 = 0#1
  wrapper : readsImage (mappedRead a.physical a.initial) a.b.entry (fetchImage .linuxRV)
  backed : ∀ v, (a.b.stack .linuxRV).Contains v ∨ a.b.answer.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome
  protectedCode : ∀ v, Executable .linuxRV a.b v ∨ a.b.input.Contains v ∨ a.b.window.Contains v →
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
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ rvSites,
    InitialFetchGranules (mapping a s) s (a.b.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))

  prefixFetch : ∀ s, PlatformFrame a s → ∀ j ∈ [0,4],
    InitialFetchGranules (mapping a s) s (DerNext.address a.b.derEntry j)
      (Quic.DerNext.RISCV64.prefixHalfword j) (Quic.DerNext.RISCV64.prefixHalfword (j+2))
  parserFetch : ∀ s, PlatformFrame a s → ∀ j ∈ Quic.DerNext.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (DerNext.address (a.b.derEntry + 8) j)
      (Quic.DerNext.RISCV64.halfword j) (Quic.DerNext.RISCV64.halfword (j + 2))
  policyFetch : ∀ s, PlatformFrame a s → ∀ j ∈ Quic.ExtUnderstood.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (ExtUnderstood.address a.b.policyEntry j)
      (Quic.ExtUnderstood.RISCV64.halfword j) (Quic.ExtUnderstood.RISCV64.halfword (j + 2))
  stablePrefix : ∀ s, PlatformFrame a s → ∀ j,
    StableOrdinaryRAM s (mapping a s) (protectedStage a)
      (Quic.DerNext.RISCV64.PrefixScope (a.callee.der j) (guest a s))
  stableStage : ∀ s, PlatformFrame a s → ∀ j (sub : Load .linuxRV),
    sub.actualEntry = a.b.derEntry + 8 →
    (Quic.DerNext.RISCV64.offsetWord (guest a s)).toNat + (guest a s).count ≤ a.b.extent →
    StableOrdinaryRAM (Quic.DerNext.RISCV64.afterPrefix (a.callee.der j) (guest a s)).machine (mapping a s) (protectedStage a)
      (Quic.DerNext.RISCV64.Scope sub (Quic.DerNext.RISCV64.afterPrefix (a.callee.der j) (guest a s)))
  stablePolicy : ∀ s, PlatformFrame a s → (policyGuest a s).count = 3 →
    StableOrdinaryRAM s (mapping a s) (protectedOID a)
      (Quic.ExtUnderstood.RISCV64.Scope a.callee.policy (policyGuest a s))
  stableWrite : ∀ s, PlatformFrame a s → ∀ j (sub : Load .linuxRV),
    sub.actualEntry = a.b.derEntry + 8 →
    (Quic.DerNext.RISCV64.offsetWord (guest a s)).toNat + (guest a s).count ≤ a.b.extent →
    StableWordRAM (Quic.DerNext.RISCV64.afterPrefix (a.callee.der j) (guest a s)).machine (protectedStage a)
  stablePolicyWrite : ∀ s, PlatformFrame a s → (policyGuest a s).count = 3 → StableWordRAM s (protectedOID a)

end Quic.CertExts.RISCV64
