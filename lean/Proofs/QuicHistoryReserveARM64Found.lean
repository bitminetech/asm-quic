import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64RingGate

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

theorem found {i : Nat} (hi : i < c.d.a.ring.length) (yes : qualified c.d.a.ring[i] = true)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    Reaches c s (.ringFound i) (.history c.d.a.ring[i].time 0) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_pos yes] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,ptr,_,src⟩ := regs
  have span := (slotSpan c.d hi).part (w := 8) 8 (by decide) (by decide)
  obtain ⟨p,hp⟩ := loadWordAt 12 14 8 hb (by decide) (by decide +kernel)
    (by rw [ptr];exact offPlus _ _ 8) span rfl
  obtain ⟨last,ht⟩ := jumpAt (yes := 43) 32 hp (by decide) (by decide +kernel) (by unfold address;bv_omega)
  let t := (set b 14 (word c.d.a.readByte (c.d.key.g.slot i + 8))).advancePC.setPC (address c.d.b.entry 43)
  have path : Route c s (events os c.d.key (.ringFound i)) t := by
    rw [← offPlus c.d.b.state (c.d.key.g.slot i) 8] at p
    exact .append first (p.cons last)
  have old : Offset c.d.b.state c.d.key.g.old = Offset c.d.b.state (c.d.key.g.old + 24*0) := by simp
  exact finishBlock (t := t) ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆,src.trans old,foundTime c.d hi⟩ path trivial

end Quic.HistoryReserve.ARM64
