import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Choose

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

variable {data : Bytes} {dest cap : Nat}

theorem publishBlock (hd : dest < 2^64) (hc : cap < 2^64)
    (h : Invariant c (.publishing dest cap) data s) :
    Reaches c s .publish (if dest = payload c.d.a.historyBlock then .success else .release)
      (publish data (descriptor c.d.a c.d.l.cap) dest cap (retained c.d.a).length) := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨base,ptr,old,count,value,size⟩ := regs
  let b := c.d.key.g.trailer
  have fit : Span c.d b 24 := trailerSpan c.d
  have hs : At c data 84 s := ⟨ready,pc⟩
  have de : (BitVec.ofNat 64 dest).toNat = dest := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hd]
  have ce : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc]
  have ne : (BitVec.ofNat 64 c.d.key.g.count).toNat = (retained c.d.a).length := by
    rw [show c.d.key.g.count = _ from (scanCount c.d.l).1,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound c.d.l)]
  obtain ⟨p₁,h₁⟩ := storePairAt 21 26 23 0 hs (by decide) (by decide +kernel)
    (by rw [ptr];simp [b]) (fit.take (by decide)) value size
  obtain ⟨p₂,h₂⟩ := storeWordAt 21 24 16 h₁ (by decide) (by decide +kernel)
    (by change reg s 21 + 16 = _;rw [ptr];exact offPlus _ _ 16)
    (fit.part 16 (by decide) (by decide)) (x := BitVec.ofNat 64 c.d.key.g.count) count
  obtain ⟨p₃,ht⟩ := branchEq (yes := 93) (no := 88) 22 26 24 (dest = payload c.d.a.historyBlock)
    h₂ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold address;bv_omega) rfl
    (by change reg s 22 = reg s 26 ↔ _;rw [old,value];exact oldWord c.d hd)
  rw [de,ce,ne] at ht
  have route := p₁.cons (p₂.cons p₃)
  refine finishBlock ?_ (by unfold events; simp only [offPlus];exact route) trivial
  split
  next same =>
    rw [if_pos same] at ht
    exact ⟨ht.1,ht.2,trivial⟩
  next diff =>
    rw [if_neg diff] at ht
    exact ⟨ht.1,ht.2,base,old⟩


end Quic.HistoryReserve.ARM64
