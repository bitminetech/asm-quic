import Expected.QuicDropSpaceRecordsRISCV64Plan

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def protect (g : Guest) (n : Nat) := ∀ i < 8, n ≠ (savePhys g 15 + BitVec.ofNat 64 i).toNat
def FetchScope (b : Address) (sites : List Nat) (p : Address) (size : Nat) :=
  ∃ i ∈ sites, (p = b + BitVec.ofNat 64 i ∧ (size = 2 ∨ size = 4)) ∨
    (p = b + BitVec.ofNat 64 i + 2 ∧ size = 2)

def leafScope (g : Guest) (p : Address) (size : Nat) (kind : MemoryAccessType mem_payload) :=
  (kind = .InstructionFetch () ∧
    (FetchScope (g.base-672) Quic.RecordAt.RISCV64.offsets p size ∨
     FetchScope (g.base-2544) Quic.Space.RISCV64.offsets p size)) ∨
  (kind = .Load .Data ∧ size = 8 ∧
    (p = slot g 112 ∨ ∃ off : Address, (off = 2208 ∨ off = 2200 ∨ off = 2192) ∧
       p = connection g.key + off))

open Quic.RingTidy.RISCV64 (scanPC siteHigh)

/-- Ordinary RAM and fetch grants for the three leaf bodies. Addresses for
the data accesses, their permissions, the argument words and all results
are established by the caller proof. -/
structure Platform (g : Guest) : Prop extends Grants g where
  leafRAM : ∀ m, Frame g m → StableOrdinaryRAM m (g.view m) (protect g) (leafScope g)
  leafWord : ∀ m, Frame g m → StableWordRAM m (protect g)
  record : ∀ m, Frame g m → ∀ off ∈ Quic.RecordAt.RISCV64.offsets,
    InitialFetchGranules (g.view m) m (g.base-672+BitVec.ofNat 64 off)
      (Quic.RecordAt.RISCV64.imageHalf off) (Quic.RecordAt.RISCV64.highHalf (g.view m) (g.base-672) off)
  space : ∀ m, Frame g m → ∀ off ∈ Quic.Space.RISCV64.offsets,
    InitialFetchGranules (g.view m) m (g.base-2544+BitVec.ofNat 64 off)
      (Quic.Space.RISCV64.imageHalf off) (Quic.Space.RISCV64.imageHalf (off+2))
  ring : ∀ m t, Frame g m → Frame g t → ∀ i : Fin Quic.RingTidy.RISCV64.sites.length,
    InitialFetchGranules (g.view m) t (scanPC (g.base-48) Quic.RingTidy.RISCV64.offsets[i.val]!)
      Quic.RingTidy.RISCV64.sites[i.val].1.low (siteHigh i)


end Quic.DropSpaceRecords.RISCV64
