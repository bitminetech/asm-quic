import Expected.QuicDiscardSpaceRecordImage
import Expected.QuicDropSpaceRecordsRISCV64Baseline
import Expected.QuicDiscardSpaceRISCV64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered


open Quic.DropSpaceRecords.RISCV64 (Guest)
def recordSaved (s : RAMMachine) (i : Nat) : Address :=
  [reg s .x1,reg s .x8,reg s .x9,reg s .x18,reg s .x19,reg s .x20,reg s .x21,reg s .x22,reg s .x23,reg s .x24,reg s .x25,reg s .x26,reg s .x27][i]?.getD 0

def recordGuest {l : Load .linuxRV} (a : Invocation) (d : Children l) (s : RAMMachine) : Guest :=
  let p := buffers a
  ⟨d.load .records, recordInput p d (stateBytes (mappedBytesView a.physical a.initial) p)
    (requestBytes (mappedBytesView a.physical a.initial) p), recordLayout p d a.input, s, recordSaved s,
    a.physical, recordLoan p d (fun _ => True), reg s .mstatus⟩

open Quic.RISCV64.WordRAM
open Quic.Vget (relativeAddress)
open Quic.DropSpaceRecords.RISCV64 (writer readable leafScope protect)
open Quic.RingTidy.RISCV64 (scanPC siteHigh)

/-- Platform grants for the linked instruction fetches and ordinary RAM.
    They hold for every choice of data and volatile registers in the caller frame. -/
structure RecordPlatform (a : Invocation) (g : Guest) : Prop where
  instruction : ∀ m, CallFrame a m → ∀ site ∈ DropSpaceRecords.RISCV64.sites,
    InitialFetchGranules (g.view m) m (relativeAddress g.base site.offset)
      (DropSpaceRecords.RISCV64.halfword site.offset) (DropSpaceRecords.RISCV64.halfword (site.offset+2))
  read : ∀ m, CallFrame a m → ∀ p w, readable g p w →
    OrdinaryRead (g.view m) m p w (.Load .Data) ∧
    (transform_effective_address (.Virtaddr p) (.Load .Data)).run m = .ok (.Virtaddr p) m
  word : ∀ m, CallFrame a m → ∀ p, writer g p → OrdinaryWordWrite m p (g.phys p)
  leafRAM : ∀ m, CallFrame a m → StableOrdinaryRAM m (g.view m) (protect g) (leafScope g)
  leafWord : ∀ m, CallFrame a m → StableWordRAM m (protect g)
  record : ∀ m, CallFrame a m → ∀ off ∈ Quic.RecordAt.RISCV64.offsets,
    InitialFetchGranules (g.view m) m (g.base-672+BitVec.ofNat 64 off)
      (Quic.RecordAt.RISCV64.imageHalf off) (Quic.RecordAt.RISCV64.highHalf (g.view m) (g.base-672) off)
  space : ∀ m, CallFrame a m → ∀ off ∈ Quic.Space.RISCV64.offsets,
    InitialFetchGranules (g.view m) m (g.base-2544+BitVec.ofNat 64 off)
      (Quic.Space.RISCV64.imageHalf off) (Quic.Space.RISCV64.imageHalf (off+2))
  ring : ∀ m t, CallFrame a m → CallFrame a t → ∀ i : Fin Quic.RingTidy.RISCV64.sites.length,
    InitialFetchGranules (g.view m) t (scanPC (g.base-48) Quic.RingTidy.RISCV64.offsets[i.val]!)
      Quic.RingTidy.RISCV64.sites[i.val].1.low (siteHigh i)

structure RecordEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  text : RecordImage (buffers a) d (mappedRead a.physical a.initial) (fun _ => True)
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  codeAligned : (d.load .records).actualEntry.toNat % 4 = 0
  away : let b := recordBuffers (buffers a) d
         246 ≤ (b.ret-b.base).toNat ∧ 42 ≤ (b.ret-(b.base-672)).toNat ∧
           20 ≤ (b.ret-(b.base-2544)).toNat ∧ 42 ≤ (b.ret-(b.base-48)).toNat
  platform : RecordPlatform a (recordGuest a d a.initial)

end Quic.DiscardSpace.Machine.RISCV64
