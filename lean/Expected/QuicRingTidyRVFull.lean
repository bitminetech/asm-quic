import Expected.QuicRingTidyRVScan
import Expected.QuicRingTidyRVPrefix
import Expected.QuicRingTidyRVSuffix
import Expected.QuicRingTidyLinked

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  mapping : LinuxMapping
  entry : RAMMachine
  base : Address
  metadata : Address
  records : Address
  headPhysical : Address
  countPhysical : Address
  target : Address

def Call.capacity (c : Call) : Address := mappedBytes c.mapping (c.metadata + 0) 8
def Call.head (c : Call) : Address := mappedBytes c.mapping (c.metadata + 8) 8
def Call.count (c : Call) : Address := mappedBytes c.mapping (c.metadata + 16) 8
def Call.first (c : Call) : RAMMachine := prefixNext c.entry c.base .x12 c.capacity
def Call.second (c : Call) : RAMMachine := prefixNext c.first (c.base + 2) .x13 c.head
def Call.prefix (c : Call) : RAMMachine := PrefixState c.mapping c.entry c.base c.metadata

def Call.finalHead (c : Call) : Address :=
  BitVec.ofNat 64 (nextHead (mappedLive c.mapping c.records) c.capacity.toNat c.head.toNat c.count.toNat)

def Call.finalCount (c : Call) : Address :=
  BitVec.ofNat 64 (nextCount (mappedLive c.mapping c.records) c.capacity.toNat c.head.toNat c.count.toNat)

def Call.exit (c : Call) : Address := scanPC c.base 34
def Call.headStored (c : Call) (s : RAMMachine) : RAMMachine :=
  suffixStore s c.exit c.headPhysical c.finalHead

def Call.countStored (c : Call) (s : RAMMachine) : RAMMachine :=
  suffixStore (c.headStored s) (c.exit + 2) c.countPhysical c.finalCount

def Call.statusSet (c : Call) (s : RAMMachine) : RAMMachine :=
  suffixStatus (c.countStored s) (c.exit + 2 + 2)

def Call.finished (c : Call) (s : RAMMachine) : RAMMachine :=
  suffixReturn (c.statusSet s) (c.exit + 2 + 2 + 2) c.target

def Call.run (c : Call) : SailM (Option Nat) := do
  if !(← threeLoads) then return none
  match ← scanLoop c.base (c.count.toNat + 1) with
  | none => pure none
  | some steps =>
    if ← storesAndReturn then pure (some (steps + 7)) else pure none

structure FullEntry (c : Call) : Prop where
  ring : c.entry.regs.get? .x11 = some c.records
  inside : c.head.toNat < c.capacity.toNat
  bounded : c.count.toNat ≤ c.capacity.toNat
  cap : PrefixLoadGrant c.mapping c.entry c.base c.metadata 0 0x6110 0x6514
  head : PrefixLoadGrant c.mapping c.first (c.base + 2) c.metadata 8 0x6514 0x6918
  count : PrefixLoadGrant c.mapping c.second (c.base + 2 + 2) c.metadata 16 0x6918 0xcf11
  scan : ScanPlatform c.mapping c.prefix c.base c.records c.capacity
  suffix : ∀ s : RAMMachine, ScanFrame c.prefix s →
    s.regs.get? .PC = some c.exit →
    s.regs.get? .x13 = some c.finalHead →
    s.regs.get? .x14 = some c.finalCount →
    SuffixStoreGrant c.mapping s c.exit c.metadata 8 c.headPhysical c.finalHead (r 13) 0xe514 0xe918 ∧
    SuffixStoreGrant c.mapping (c.headStored s) (c.exit + 2) c.metadata 16
      c.countPhysical c.finalCount (r 14) 0xe918 0x4501 ∧
    SuffixFetchGrant c.mapping (c.countStored s) (c.exit + 2 + 2) 0x4501 0x8082 ∧
    SuffixReturnGrant c.mapping (c.statusSet s) (c.exit + 2 + 2 + 2) c.target

def FullScratch (q : Register) : Prop :=
  ScanScratch q ∨ q = .x10 ∨ q = .x12

def FullExecutionExpected : Prop :=
  ∀ (c : Call), FullEntry c →
    ∃ steps after, c.run.run c.entry = .ok (some steps) after ∧
      steps ≤ 13 * c.count.toNat + 15 ∧
      after.regs.get? .PC = some c.target ∧
      after.regs.get? .x10 = some 0 ∧
      (∀ q, ¬ FullScratch q → after.regs.get? q = c.entry.regs.get? q) ∧
      after.mem = (patchWord (patchWord c.entry c.headPhysical c.finalHead)
        c.countPhysical c.finalCount).mem

def LinkedFullExecutionExpected : Prop :=
  ∀ (load : Quic.Put24.Contract.Load .linuxRV) (site : Linked.Site) (c : Call),
    Linked.LinkedCall .linuxRV load site c.mapping.byteAt →
    c.base = load.actualEntry → c.target = load.actualCall + 4 →
    FullEntry c →
    load.actualCall + Linked.displacement .linuxRV site = c.base ∧
    ∃ steps after, c.run.run c.entry = .ok (some steps) after ∧
      steps ≤ 13 * c.count.toNat + 15 ∧
      after.regs.get? .PC = some c.target ∧
      after.regs.get? .x10 = some 0 ∧
      (∀ q, ¬ FullScratch q → after.regs.get? q = c.entry.regs.get? q) ∧
      after.mem = (patchWord (patchWord c.entry c.headPhysical c.finalHead)
        c.countPhysical c.finalCount).mem

end Quic.RingTidy.RISCV64
