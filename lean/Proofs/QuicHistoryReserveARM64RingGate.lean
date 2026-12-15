import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64RingBits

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

def ringEvents (k : Public) (i : Nat) :=
  [cpu k 28 none,
       cpu k 29 (some (.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)),
       cpu k 30 none,
       cpu k 31 none,
       cpu k 32 none,
       cpu k 33 none]

theorem ringGate {i : Nat} (hi : i < c.d.a.ring.length)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if qualified c.d.a.ring[i] = true then 34 else 36) t ∧
      Registers c t (.ring i) ∧ Route c s (ringEvents c.d.key i) t := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := regs
  have span := (slotSpan c.d hi).part (w := 8) 16 (by decide) (by decide)
  obtain ⟨p,hp⟩ := loadWordAt 12 14 16 hb (by decide) (by decide +kernel)
    (by rw [ptr];exact offPlus _ _ 16) span rfl
  obtain ⟨t,ht,rt,last⟩ := flagBits hp (qualified c.d.a.ring[i] = true) (slotTest c.d hi)
  refine ⟨t,ht,⟨(rt 27 (by decide)).trans r₁,
    (rt 19 (by decide)).trans r₂,
    (rt 21 (by decide)).trans r₃,
    (rt 22 (by decide)).trans r₄,
    (rt 23 (by decide)).trans r₅,
    (rt 24 (by decide)).trans r₆,
    (rt 9 (by decide)).trans base,
    (rt 12 (by decide)).trans ptr,
    (rt 13 (by decide)).trans cnt,
    (rt 25 (by decide)).trans src⟩,?_⟩
  simp only [ringEvents,offPlus]
  exact Route.append first (p.cons last)

end Quic.HistoryReserve.ARM64
