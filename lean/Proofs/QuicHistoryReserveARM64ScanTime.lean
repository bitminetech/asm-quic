import Proofs.QuicHistoryReserveTime
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Count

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

theorem zeroAt {data : Bytes} {j yes : Nat} (r : BitVec 5) (o : Address)
    (P : Prop) [Decidable P] (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .cbz .W64 false (.gpr r) o)
    (taken : address c.d.b.entry j + o = address c.d.b.entry yes)
    (eq : reg s r = 0 ↔ P) :
    let t := s.setPC (address c.d.b.entry (if P then yes else j+1))
    Route c s [cpu c.d.key j none] t ∧ At c data (if P then yes else j+1) t := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change (if reg s r == 0 then s.setPC (s.pc+o) else s.setPC (s.pc+4)) = _
    simp only [beq_iff_eq,eq,h.2,taken,nextAddress]
    split <;> rfl

variable {i low : Nat}

theorem testEnd (hi : i ≤ c.d.a.history.entries.length)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if i = c.d.a.history.entries.length then 50 else 44) t ∧
      Registers c t (.history low i) ∧ Route c s (events os c.d.key .endHistory) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  have hs : At c c.d.a.readByte 43 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := zeroAt (yes := 50) 24 28 (i = c.d.a.history.entries.length) hs
    (by decide) (by decide +kernel) (by unfold address;bv_omega) (by rw [r₆];exact noTimes c.d hi)
  exact ⟨_,hp,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩,p⟩

theorem endHistory (hit : Registered.cutoff c.d.a.ring = some low)
    (skip : (geometry c.d.l).skipped = c.d.a.history.entries.length)
    (h : Invariant c (.history low c.d.a.history.entries.length) c.d.a.readByte s) :
    Reaches c s .endHistory .count c.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testEnd (Nat.le_refl _) h
  rw [if_pos rfl] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans cnt,src.trans ptr⟩ route trivial

theorem testTime (hi : i < c.d.a.history.entries.length) (small : low < 2^64)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if low ≤ c.d.a.history.entries[i].time then 50 else 47) t ∧
      Registers c t (.history low i) ∧ Route c s (events os c.d.key (.cutoff i)) t := by
  obtain ⟨b,hb,regs,first⟩ := testEnd (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨p,hp⟩ := loadWordAt 25 9 8 hb (by decide) (by decide +kernel)
    (by rw [src];exact offPlus _ _ 8) (timeSpan c.d hi) rfl
  obtain ⟨q,hq⟩ := branchCond (yes := 50) (no := 47) .CS 9 14 16 (low ≤ c.d.a.history.entries[i].time) hp
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold address;bv_omega) rfl (by
      change (cmpFlags (word c.d.a.readByte (c.d.key.g.old+24*i+8)) (reg b 14)).c = true ↔ _
      rw [carryTest,decide_eq_true_eq,lo];exact timeTest c.d hi small)
  refine ⟨_,hq,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩,?_⟩
  simp only [events,offPlus]
  exact Route.append first (p.cons q)

theorem atCutoff (hit : Registered.cutoff c.d.a.ring = some low) (hi : i < c.d.a.history.entries.length)
    (ge : low ≤ c.d.a.history.entries[i].time) (small : low < 2^64) (skip : (geometry c.d.l).skipped = i)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    Reaches c s (.cutoff i) .count c.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testTime hi small h
  rw [if_pos ge] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans cnt,src.trans ptr⟩ route trivial

end Quic.HistoryReserve.ARM64
