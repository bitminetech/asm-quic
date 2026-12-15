import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Choose

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {data : Bytes} {dest cap : Nat}

theorem publishBlock (hd : dest < 2^64) (hc : cap < 2^64)
    (h : Invariant c (.publishing dest cap) data s) :
    Reaches c s .publish (if dest = payload c.d.a.historyBlock then .success else .release)
      (publish data (descriptor c.d.a c.d.l.cap) dest cap (retained c.d.a).length) := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨base,ptr,old,count,value,size⟩ := regs
  let b := c.d.key.g.trailer
  have fit : Span c.d b 24 := trailerSpan c.d
  have hs : At c data 390 s := ⟨ready,pc⟩
  have de : (BitVec.ofNat 64 dest).toNat = dest := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hd]
  have ce : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc]
  have ne : (BitVec.ofNat 64 c.d.key.g.count).toNat = (retained c.d.a).length := by
    rw [show c.d.key.g.count = _ from (scanCount c.d.l).1,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound c.d.l)]
  obtain ⟨p₁,h₁⟩ := loadLocal .rax 24 5 (by decide) hs 100 (by decide) rfl rfl rfl
  obtain ⟨p₂,h₂⟩ := storeAt .r12 .rax 0 4 h₁ 101 (by decide) rfl rfl
    (by change s.regs.r12 + 0 = _;rw [ptr];simp [b]) (fit.take (by decide))
    (x := BitVec.ofNat 64 dest) value
  obtain ⟨p₃,h₃⟩ := loadLocal .rcx 0 4 (by decide) h₂ 102 (by decide) rfl rfl rfl
  obtain ⟨p₄,h₄⟩ := storeAt .r12 .rcx 8 5 h₃ 103 (by decide) rfl rfl
    (by change s.regs.r12 + 8 = _;rw [ptr];exact offPlus _ _ 8) (fit.part 8 (by decide) (by decide))
    (x := BitVec.ofNat 64 cap)
    ((localPreserved (s := s) (j := 0) (fit.take (by decide)) (BitVec.ofNat 64 dest)
      (by decide)).trans size)
  obtain ⟨p₅,h₅⟩ := loadLocal .rcx 8 5 (by decide) h₄ 104 (by decide) rfl rfl rfl
  have n : localWord c (ramPut c (ramPut c s b (BitVec.ofNat 64 dest)) (b+8) (BitVec.ofNat 64 cap)) 8 =
      BitVec.ofNat 64 c.d.key.g.count := by
    rw [localPreserved (fit.part 8 (by decide) (by decide)) _ (by decide),
      localPreserved (fit.take (by decide)) _ (by decide)];exact count
  obtain ⟨p₆,h₆⟩ := storeAt .r12 .rcx 16 5 h₅ 105 (by decide) rfl rfl
    (by change s.regs.r12 + 16 = _;rw [ptr];exact offPlus _ _ 16)
    (fit.part 16 (by decide) (by decide)) (x := BitVec.ofNat 64 c.d.key.g.count) n
  obtain ⟨p₇,ht⟩ := branchEq (yes := 444) .rax .r13 21 (dest = payload c.d.a.historyBlock) h₆ 106
    (by decide) (by decide) rfl rfl rfl rfl (by unfold Offset;bv_omega) (by decide)
    (by change localWord c s 24 = s.regs.r13 ↔ _;rw [value,old];exact eq_comm.trans (oldWord c.d hd))
  rw [de,ce,ne] at ht
  have route := p₁.cons (p₂.cons (p₃.cons (p₄.cons (p₅.cons (p₆.cons p₇)))))
  refine finishBlock ?_ (by unfold events; simp only [offPlus];exact route) trivial
  split
  next same =>
    rw [if_pos same] at ht
    exact ⟨ht.1,ht.2,trivial⟩
  next diff =>
    rw [if_neg diff] at ht
    exact ⟨ht.1,ht.2,base,old⟩


end Quic.HistoryReserve.X86_64
