import Proofs.QuicStreamLostCut
import Proofs.QuicStreamLostARM64Retry
namespace Quic.StreamLoss.ARM64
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

def cmpFlags (a b : Address) : PState := (AddWithCarry64 a (~~~b) true).2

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

theorem clipAt (h : At c c.d.marked 19 s) (x : reg s 21 = c.d.q.first)
    (y : reg s 9 = c.d.s.acknowledged) :
    let b := s.setPState (cmpFlags (reg s 21) (reg s 9))
    let t := (set b 21 c.d.start).setPC (address c.d.b.entry 21)
    Route c s [cpu c.d.key 19 none,cpu c.d.key 20 none] t ∧ At c c.d.marked 21 t := by
  let b := (s.setPState (cmpFlags (reg s 21) (reg s 9))).advancePC
  have first : Route c s [cpu c.d.key 19 none] b := by
    refine tick (i := 19) (op := .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _;rw [h.2];rfl
    · simp [b,program,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
        State.readReg,State.writeReg,cmpFlags,State.writeReg64,reg,HeapAlloc.ARM64.reg]
  have pc : b.pc = address c.d.b.entry 20 := by change s.pc+4 = _;rw [h.2,nextAddress]
  have test : ConditionHolds .CC b.pstate = true ↔ c.d.q.first < c.d.s.acknowledged := by
    change (!(cmpFlags (reg s 21) (reg s 9)).c) = true ↔ _
    rw [carryTest,x,y];simp [BitVec.lt_def]
  refine ⟨first.cons (tick (i := 20) (op := .condSelect .W64 .CSEL (.gpr 21) (.gpr 9) (.gpr 21) .CC)
    (by decide) pc h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_),
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller b.pc none = _;rw [pc];rfl
  · change (set b 21 (if ConditionHolds .CC b.pstate then reg s 9 else reg s 21)).setPC
      (b.pc+4) = _
    rw [y,x,pc,nextAddress,c.d.chosen]
    simp only [test]
    unfold b
    rw [x,y];rfl

structure Clipped (c : Call os) (s : State) : Prop where
  state : reg s 20 = c.d.b.state
  first : reg s 21 = c.d.start
  stop : reg s 22 = c.d.q.stop
  zero : reg s 0 = 0

theorem clipBlock (h : At c c.d.marked 18 s) (g : Inputs c s) (live : c.d.key.reset = false) :
    ∃ t, At c c.d.marked (if c.d.key.needed = false then 29 else 23) t ∧
      Clipped c t ∧ Route c s (clipEvents c.d.key) t := by
  obtain ⟨p,hp⟩ := loadAt 9 20 112 h (by decide) (by decide +kernel)
    (by rw [g.state];rfl) h.1.view.frontier rfl
  obtain ⟨q,hq⟩ := clipAt hp g.first rfl
  obtain ⟨r,hr⟩ := branchCond (yes := 29) (no := 23) .CS 21 22 28 (c.d.key.needed = false) hq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by unfold address;bv_omega) rfl
    (by
      change (cmpFlags c.d.start (reg s 22)).c = true ↔ _
      rw [carryTest,g.stop,decide_eq_true_eq]
      exact c.d.skipTest live)
  exact ⟨_,hr,(by exact ⟨g.state,rfl,g.stop,g.zero⟩),p.cons (q.append r)⟩

end Quic.StreamLoss.ARM64
