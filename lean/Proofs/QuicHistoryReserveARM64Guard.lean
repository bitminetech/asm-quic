import Proofs.QuicHistoryReserveGuard
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Init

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

theorem higher (a b : Address) : ConditionHolds .HI (cmpFlags a b) = true ↔ b.toNat < a.toNat := by
  have h := lowerSame a b
  change (!ConditionHolds .HI (cmpFlags a b)) = true ↔ _ at h
  rw [← Nat.not_le,← h]
  simp

theorem heapGuard (h : Invariant c .nonzero c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if c.d.a.heap.bytes < c.d.a.requestSlots then 95 else 13) t ∧
      Registers c t .bounded ∧ Route c s (events os c.d.key .heapSize) t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.d.a.readByte 10 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := loadWordAt 27 9 952 hs (by decide) (by decide +kernel)
    (by rw [state];rfl) (heapSpan c.d) rfl
  obtain ⟨last,ht⟩ := branchCond (yes := 95) (no := 13) .HI 19 9 332
    (c.d.a.heap.bytes < c.d.a.requestSlots) hp (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by unfold address;bv_omega) rfl (by
      rw [higher]
      change (word c.d.a.readByte 952).toNat < (reg s 19).toNat ↔ _
      rw [slots];exact oversized c.d (slotLimit c.data))
  exact ⟨_,ht,⟨state,slots,req⟩,p.cons last⟩

theorem large (big : c.d.a.heap.bytes < c.d.a.requestSlots)
    (h : Invariant c .nonzero c.d.a.readByte s) :
    Reaches c s .heapSize .failure c.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := heapGuard h
  rw [if_pos big] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem bounded (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .nonzero c.d.a.readByte s) :
    Reaches c s .heapSize .bounded c.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := heapGuard h
  rw [if_neg (Nat.not_lt.mpr small)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial

end Quic.HistoryReserve.ARM64
