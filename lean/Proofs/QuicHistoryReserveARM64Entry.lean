import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Request

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}


theorem zero (z : c.d.a.requestSlots = 0)
    (h : Invariant c .start c.d.a.readByte s) :
    Reaches c s .start .success c.d.a.readByte := by
  obtain ⟨rfl,_⟩ := h
  obtain ⟨t,ht,regs,path⟩ := startBlock c
  rw [if_pos z] at ht
  exact finishBlock (t := t) ⟨ht.1,ht.2,trivial⟩ path trivial

theorem nonzero (z : c.d.a.requestSlots ≠ 0)
    (h : Invariant c .start c.d.a.readByte s) :
    Reaches c s .start .nonzero c.d.a.readByte := by
  obtain ⟨rfl,_⟩ := h
  obtain ⟨t,ht,regs,path⟩ := startBlock c
  rw [if_neg z] at ht
  exact finishBlock (t := t) ⟨ht.1,ht.2,regs⟩ path trivial

end Quic.HistoryReserve.ARM64
