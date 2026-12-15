import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Request
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)


theorem zero (z : c.g.d.a.requestSlots = 0)
    (h : Invariant c .start c.g.d.a.readByte s) :
    Reaches c s .start .success c.g.d.a.readByte := by
  obtain ⟨rfl,_⟩ := h
  obtain ⟨t,ht,regs,path⟩ := startBlock c
  rw [if_pos z] at ht
  exact finishBlock (t := t) ⟨ht.1,ht.2,trivial⟩ path trivial

theorem nonzero (z : c.g.d.a.requestSlots ≠ 0)
    (h : Invariant c .start c.g.d.a.readByte s) :
    Reaches c s .start .nonzero c.g.d.a.readByte := by
  obtain ⟨rfl,_⟩ := h
  obtain ⟨t,ht,regs,path⟩ := startBlock c
  rw [if_neg z] at ht
  exact finishBlock (t := t) ⟨ht.1,ht.2,regs⟩ path trivial
end Quic.HistoryReserve.RVBody
