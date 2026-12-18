import Expected.QuicPeerStreamRISCV64Platform

noncomputable section
namespace Quic.PeerStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

open Quic.StreamFind.RISCV64 (StableRAM siteHalf)

/-- Only the translated output word is writable during the lookup. -/
def lookupFoot (a : Invocation) (i : Nat) :=
  ∀ j < 8, (a.physical (a.b.lookupOut .linuxRV) + BitVec.ofNat 64 j).toNat ≠ i

def lookupScope (a : Invocation) (v : Address) (n : Nat) (op : MemoryAccessType mem_payload) :=
  (op = .InstructionFetch () ∧ ∃ row ∈ StreamFind.RISCV64.instructions,
    let pc := a.b.lookup + BitVec.ofNat 64 row.1
    (v = pc ∧ (n = 2 ∨ n = 4)) ∨ (v = pc + 2#64 ∧ n = 2)) ∨
  (op = .Load .Data ∧ n = 8 ∧ (inside a.b.arena v 8 ∨ inside a.b.input v 8))

structure LookupLease (a : Invocation) : Prop where
  stable : ∀ s, PlatformFrame a s → StableRAM (mapping a s) (lookupFoot a) (lookupScope a)
  code : ∀ s, PlatformFrame a s → ∀ row ∈ StreamFind.RISCV64.instructions,
    InitialFetchGranules (mapping a s) s (a.b.lookup + BitVec.ofNat 64 row.1)
      (siteHalf row.1) (siteHalf (row.1 + 2))
  resume : ∀ s, PlatformFrame a s →
    OrdinaryRead (mapping a s) s (a.b.lookupRet .linuxRV) 2 (.InstructionFetch ())

end Quic.PeerStream.RISCV64
