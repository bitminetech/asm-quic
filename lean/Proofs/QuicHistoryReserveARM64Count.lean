import Proofs.QuicHistoryReserveTestCount
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Acquired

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

theorem carryTest (a b : Address) : (cmpFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem lowerSame (a b : Address) : ConditionHolds .LS (cmpFlags a b) = true ↔ a.toNat ≤ b.toNat := by
  have z : (cmpFlags a b).z = true ↔ a = b := cmpFlag a b
  change (!( (cmpFlags a b).c && !(cmpFlags a b).z)) = true ↔ _
  rw [carryTest]
  have same : a = b ↔ a.toNat = b.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  simp [z,same] <;> omega

theorem branchCond {data : Bytes} {j yes no : Nat} (cond : CondCode) (r q : BitVec 5) (o : Address)
    (P : Prop) [Decidable P] (h : At c data j s) (hj : j < words.length) (hj' : j+1 < words.length)
    (dec : instruction j = .addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr q) .LSL 0)
    (branch : instruction (j+1) = .bCond cond o)
    (taken : address c.d.b.entry (j+1) + o = address c.d.b.entry yes)
    (fall : j + 2 = no) (eq : ConditionHolds cond (cmpFlags (reg s r) (reg s q)) = true ↔ P) :
    let t := (s.setPState (cmpFlags (reg s r) (reg s q))).setPC
      (address c.d.b.entry (if P then yes else no))
    Route c s [cpu c.d.key j none,cpu c.d.key (j+1) none] t ∧
      At c data (if P then yes else no) t := by
  let b := (s.setPState (cmpFlags (reg s r) (reg s q))).advancePC
  have first : Route c s [cpu c.d.key j none] b := by
    refine tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [h.2];rfl
    · simp [b,program,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,
        State.writeReg,cmpFlags,State.writeReg64,reg,HeapAlloc.ARM64.reg]
  have pc : b.pc = address c.d.b.entry (j+1) := by
    change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
  refine ⟨first.cons (tick hj' pc h.1.live h.1.permission.caller branch ?_ trivial ?_),
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller b.pc none = _
    rw [pc];rfl
  · change (if ConditionHolds cond (cmpFlags (reg s r) (reg s q)) then b.setPC (b.pc + o)
      else b.setPC (b.pc+4)) = _
    have other : address c.d.b.entry (j+1) + 4 = address c.d.b.entry no := by
      subst no
      simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add];bv_omega
    simp only [eq,pc,taken,other]
    split <;> rfl


theorem countBlock (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .count c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if stays c.d then 71 else 54) t ∧
      Registers c t (.compare (payload c.d.a.historyBlock) c.d.a.history.capacity) ∧
      Registers c t .allocate ∧ Route c s (events os c.d.key .count) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := h
  let a := (set s 10 (reg s 19 + reg s 24)).advancePC
  have first : Route c s [cpu c.d.key 50 none] a := by
    refine tick (i := 50) (op := .addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 24) .LSL 0)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [pc];rfl
    · simp [a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry,shiftVal,shift64]
  have sum : reg a 10 = BitVec.ofNat 64 (c.d.key.g.slots+c.d.key.g.count) := by
    change reg s 19 + reg s 24 = _
    rw [r₂,r₆,BitVec.ofNat_add]
  have ha : At c c.d.a.readByte 51 a := by
    refine ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
    change s.pc+4 = _
    rw [pc];exact nextAddress _ 50
  obtain ⟨mid,hb⟩ := moveAt 26 22 ha (by decide) (by decide +kernel) r₄ rfl
  obtain ⟨p,hp⟩ := branchCond (yes := 71) (no := 54) .LS 10 23 72 (stays c.d) hb
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold address;bv_omega) rfl (by
      rw [lowerSame]
      change (reg a 10).toNat ≤ (reg s 23).toNat ↔ _
      rw [sum,r₅];exact capacityTest c.d small)
  exact ⟨_,hp,⟨r₁,r₃,r₄,r₆,rfl,r₅,src⟩,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,sum⟩,first.cons (mid.cons p)⟩

theorem keep (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes) (fits : ¬ needsReplacement c.d.a)
    (h : Invariant c .count c.d.a.readByte s) :
    Reaches c s .count (.compare (payload c.d.a.historyBlock) c.d.a.history.capacity) c.d.a.readByte := by
  obtain ⟨t,ht,rt,_,route⟩ := countBlock small h
  rw [if_pos ((staysIff c.d).mpr fits)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial

theorem grow (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes) (need : needsReplacement c.d.a)
    (h : Invariant c .count c.d.a.readByte s) :
    Reaches c s .count .allocate c.d.a.readByte := by
  obtain ⟨t,ht,_,rt,route⟩ := countBlock small h
  rw [if_neg (fun hs => ((staysIff c.d).mp hs) need)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial

end Quic.HistoryReserve.ARM64
