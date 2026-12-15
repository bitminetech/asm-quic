import Proofs.QuicHistoryReserveRing
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Older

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

theorem jumpAt {data : Bytes} {j yes : Nat} (o : Address) (h : At c data j s)
    (hj : j < words.length) (dec : instruction j = .b o)
    (target : address c.d.b.entry j + o = address c.d.b.entry yes) :
    let t := s.setPC (address c.d.b.entry yes)
    Route c s [cpu c.d.key j none] t ∧ At c data yes t := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change s.setPC (s.pc+o) = _
    rw [h.2,target]

def ringTest (k : Public) := [cpu k 28 none]

theorem testRing {i : Nat} (hi : i ≤ c.d.a.ring.length)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if i = c.d.a.ring.length then 41 else 29) t ∧
      Registers c t (.ring i) ∧ Route c s (ringTest c.d.key) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := h
  have hs : At c c.d.a.readByte 28 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := zeroAt (yes := 41) 13 52 (i = c.d.a.ring.length) hs (by decide)
    (by decide +kernel) (by unfold address;bv_omega) (by rw [cnt];exact noSlots c.d hi)
  exact ⟨_,hp,⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩,p⟩

theorem endRing (empty : Registered.cutoff c.d.a.ring = none)
    (h : Invariant c (.ring c.d.a.ring.length) c.d.a.readByte s) :
    Reaches c s .ringEnd .count c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_refl _) h
  rw [if_pos rfl] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,_,_,_,_,src⟩ := regs
  obtain ⟨zero,old⟩ := ringStop c.d empty
  let q := (set b 24 0).advancePC
  have p : Route c b [cpu c.d.key 41 none] q := by
    refine tick (i := 41) (op := .moveWide .W64 .MOVZ (.gpr 24) 0 0)
      (by decide) hb.2 hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial rfl
    change Event.caller b.pc none = _
    rw [hb.2];rfl
  have hq : At c c.d.a.readByte 42 q := by
    refine ⟨⟨hb.1.view,hb.1.permission,hb.1.frame,hb.1.live,hb.1.sp,hb.1.vectors,hb.1.platform⟩,?_⟩
    change b.pc+4 = _
    rw [hb.2,nextAddress]
  obtain ⟨last,ht⟩ := jumpAt (yes := 50) 32 hq (by decide) (by decide +kernel) (by unfold address;bv_omega)
  have path : Route c s (events os c.d.key .ringEnd) (q.setPC (address c.d.b.entry 50)) :=
    .append first (p.cons last)
  exact finishBlock (t := q.setPC (address c.d.b.entry 50))
    ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,zero,src.trans old⟩ path trivial

end Quic.HistoryReserve.ARM64
