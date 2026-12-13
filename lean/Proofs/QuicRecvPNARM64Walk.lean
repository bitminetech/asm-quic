import Proofs.QuicRecvPNARM64Body
import Proofs.QuicRecvPNARM64Classify

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

inductive WalkAction where
  | last | duplicate | raise | insert | lower | advance
  deriving DecidableEq

def WalkAction.offset : WalkAction → Nat
  | .last => 196
  | .duplicate => 232
  | .raise => 180
  | .insert => 188
  | .lower => 104
  | .advance => 160

def walkAction (packet lower upper : Word) : WalkAction :=
  if upper.toNat < packet.toNat then
    if packet = upper + 1 then .raise else .insert
  else if lower.toNat ≤ packet.toNat then .duplicate
  else if packet = lower - 1 then .lower else .advance

def walkTests (base : Address) (packet lower upper : Word) : List Access :=
  [plain base 76, plain base 80] ++
  if upper.toNat < packet.toNat then [plain base 168, plain base 172, plain base 176]
  else [plain base 84, plain base 88] ++
    if lower.toNat ≤ packet.toNat then []
    else [plain base 92, plain base 96, plain base 100]

private theorem readRegSame {s t : State} (h : SameRegisters s t) (r : BitVec 5) :
    w t r = w s r := by
  simp [w, State.readReg64, h.general]

private theorem compareAboveOther (s : State) (r : BitVec 5) (different : r ≠ 12#5) :
    w (cmpBranchResult (withNeighbor s 11 1) 22 12 .unequal 12) r = w s r := by
  rw [readRegSame (cmpBranchKeeps _ _ _ _ _)]
  exact movedOther _ _ _ different _

private theorem compareBelowOther (s : State) (r : BitVec 5) (different : r ≠ 12#5) :
    w (checkedNeighbor (withNeighbor s 10 (-1))) r = w s r := by
  unfold checkedNeighbor
  rw [readRegSame (cmpBranchKeeps _ _ _ _ _)]
  exact movedOther _ _ _ different _

theorem walkAfterLoad {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 76) :
    ∃ q, Fragment l s (walkTests l.actualEntry (w s 22) (w s 10) (w s 11)) [] q ∧
      q.pc = addr l.actualEntry (walkAction (w s 22) (w s 10) (w s 11)).offset ∧
      q.mem = s.mem ∧ q.status = s.status ∧ q.sp = s.sp ∧
      (∀ r : BitVec 5, r ≠ 12#5 → w q r = w s r) := by
  obtain ⟨high, hiPC, sameHigh⟩ := compareHigh ready pc
  have readyH := readyTransport ready sameHigh.memory sameHigh.status
  by_cases above : (w s 11).toNat < (w s 22).toNat
  · rw [if_pos above] at hiPC
    obtain ⟨up, upPC⟩ := compareAbove readyH hiPC
    rw [readRegSame sameHigh 22, readRegSame sameHigh 11] at upPC
    have whole := high.append up
    let q := cmpBranchResult (withNeighbor (comparedHigh s) 11 1) 22 12 .unequal 12
    have keep : SameRegisters (withNeighbor (comparedHigh s) 11 1) q := cmpBranchKeeps _ _ _ _ _
    refine ⟨q, ?_, ?_, keep.memory.trans sameHigh.memory, keep.status.trans sameHigh.status,
      keep.sp.trans sameHigh.sp, ?_⟩
    · simpa only [walkTests, if_pos above] using whole
    · unfold q
      rw [upPC, walkAction, if_pos above]
      by_cases adjacent : w s 22 = w s 11 + 1
      · rw [if_neg (not_not_intro adjacent), if_pos adjacent]
        rfl
      · rw [if_pos adjacent, if_neg adjacent]
        rfl
    · intro r different
      exact (compareAboveOther _ r different).trans (readRegSame sameHigh r)
  · rw [if_neg above] at hiPC
    obtain ⟨low, loPC, sameLow⟩ := compareLow readyH hiPC
    rw [readRegSame sameHigh 10, readRegSame sameHigh 22] at loPC
    have highLow := high.append low
    have memory := sameLow.memory.trans sameHigh.memory
    have status := sameLow.status.trans sameHigh.status
    have sp := sameLow.sp.trans sameHigh.sp
    have same (r : BitVec 5) := (readRegSame sameLow r).trans (readRegSame sameHigh r)
    by_cases inside : (w s 10).toNat ≤ (w s 22).toNat
    · rw [if_pos inside] at loPC
      refine ⟨_, ?_, ?_, memory, status, sp, fun r _ => same r⟩
      · simpa only [walkTests, if_neg above, if_pos inside, List.append_nil] using highLow
      · simpa only [walkAction, if_neg above, if_pos inside, WalkAction.offset] using loPC
    · rw [if_neg inside] at loPC
      have readyL := readyTransport ready memory status
      obtain ⟨down, downPC⟩ := compareBelow readyL loPC
      rw [same 22, same 10] at downPC
      let q := checkedNeighbor (withNeighbor (comparedLow (comparedHigh s)) 10 (-1))
      have keep : SameRegisters (withNeighbor (comparedLow (comparedHigh s)) 10 (-1)) q :=
        cmpBranchKeeps _ _ _ _ _
      refine ⟨q, ?_, ?_, keep.memory.trans memory, keep.status.trans status,
        keep.sp.trans sp, ?_⟩
      · simpa only [walkTests, if_neg above, if_neg inside, List.append_assoc] using highLow.append down
      · unfold q
        rw [downPC, walkAction, if_neg above, if_neg inside]
        by_cases adjacent : w s 22 = w s 10 - 1
        · rw [if_neg (not_not_intro adjacent), if_pos adjacent]
          rfl
        · rw [if_pos adjacent, if_neg adjacent]
          rfl
      · intro r different
        exact (compareBelowOther _ r different).trans (same r)

def iterationEvents (base ptr : Address) (packet lower upper : Word) : List Access :=
  [plain base 60, plain base 64, plain base 68, pairRead base 72 ptr] ++
    walkTests base packet lower upper

private theorem throughScanLoad {s q : State}
    (keep : ∀ reg : BitVec 5, reg ≠ 9 → reg ≠ 10 → reg ≠ 11 → q.regs.read reg = s.regs.read reg)
    (r : BitVec 5) (not9 : r ≠ 9#5) (not10 : r ≠ 10#5) (not11 : r ≠ 11#5) :
    w q r = w s r := by
  simp only [w, State.readReg64, keep r not9 not10 not11]

theorem walkIteration {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 60)
    (inRange : (w s 25).toNat < (w s 24).toNat)
    (loRead : s.mem.canRead (slotPointer s) 8 = true)
    (hiRead : s.mem.canRead (slotPointer s + 8) 8 = true) :
    let lower := s.mem.read64 (slotPointer s)
    let upper := s.mem.read64 (slotPointer s + 8)
    ∃ q, Fragment l s (iterationEvents l.actualEntry (slotPointer s) (w s 22) lower upper) [] q ∧
      q.pc = addr l.actualEntry (walkAction (w s 22) lower upper).offset ∧
      q.mem = s.mem ∧ q.status = s.status ∧ q.sp = s.sp ∧ w q 9 = slotPointer s ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → w q r = w s r) := by
  obtain ⟨m, head, mp, ms, msp, mm, ptr, lo, hi, keep⟩ := present ready pc inRange loRead hiRead
  have mr := readyTransport ready mm ms
  obtain ⟨q, body, qp, qm, qs, qsp, qkeep⟩ := walkAfterLoad mr mp
  have packet := throughScanLoad keep 22 (by decide) (by decide) (by decide)
  change w m 10 = _ at lo
  change w m 11 = _ at hi
  rw [packet, lo, hi] at body qp
  refine ⟨q, head.append body, qp, qm.trans mm, qs.trans ms, qsp.trans msp, ?_, ?_⟩
  · exact (qkeep 9 (by decide)).trans ptr
  · intro r not9 not10 not11 not12
    exact (qkeep _ not12).trans (throughScanLoad keep _ not9 not10 not11)

def slotAt (base : Address) (i : Nat) : Address :=
  base + (BitVec.ofNat 64 i <<< (4 : Nat))

def walkPlan (packet : Word) (i : Nat) : List (Word × Word) → Nat × WalkAction
  | [] => (i, .last)
  | (lo, hi) :: rest =>
    let action := walkAction packet lo hi
    if action = .advance then walkPlan packet (i + 1) rest else (i, action)

def walkEvents (code slots : Address) (packet : Word) (i : Nat) : List (Word × Word) → List Access
  | [] => [plain code 60, plain code 64]
  | (lo, hi) :: rest =>
    iterationEvents code (slotAt slots i) packet lo hi ++
      if walkAction packet lo hi = .advance then
        [plain code 160, plain code 164] ++ walkEvents code slots packet (i + 1) rest
      else []

def SlotWords (s : State) (slots : Address) (i : Nat) (pairs : List (Word × Word)) : Prop :=
  ∀ j : Fin pairs.length,
    let p := slotAt slots (i + j.val)
    s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8) 8 = true ∧
    s.mem.read64 p = pairs[j].1 ∧ s.mem.read64 (p + 8) = pairs[j].2

structure WalkInvariant (s : State) (base : Address) (packet : Word)
    (i limit : Nat) : Prop where
  slots : w s 23 = base
  pn : w s 22 = packet
  cursor : w s 25 = BitVec.ofNat 64 i
  count : (w s 24).toNat = limit

theorem slotPointerEq {s : State} {base : Address} {packet : Word} {i limit : Nat}
    (inv : WalkInvariant s base packet i limit) : slotPointer s = slotAt base i := by
  change w s 23 + (w s 25 <<< (4 : Nat)) = _
  rw [inv.slots, inv.cursor]
  rfl

theorem fetchedWalk {os : OS} {l : Load os.profile} (s : State)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 60)
    (slots : Address) (packet : Word) (i : Nat) (ranges : List (Word × Word))
    (bound : i + ranges.length ≤ 12)
    (inv : WalkInvariant s slots packet i (i + ranges.length))
    (image : SlotWords s slots i ranges) :
    let goal := walkPlan packet i ranges
    ∃ q, Fragment l s (walkEvents l.actualEntry slots packet i ranges) [] q ∧
      q.pc = addr l.actualEntry goal.2.offset ∧ q.mem = s.mem ∧ q.status = s.status ∧ q.sp = s.sp ∧
      WalkInvariant q slots packet goal.1 (i + ranges.length) ∧
      w q 21 = w s 21 ∧ w q 26 = w s 26 ∧
      (goal.2 ≠ .last → w q 9 = slotAt slots goal.1) := by
  induction ranges generalizing i s with
  | nil =>
    have endOfRanges : (w s 24).toNat ≤ (w s 25).toNat := by
      rw [inv.count, inv.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      simp
    let q := (scanChecked s).setPC (addr l.actualEntry 196)
    exact ⟨q, exhausted ready pc endOfRanges, rfl, rfl, rfl, rfl, ⟨inv.slots, inv.pn, inv.cursor, inv.count⟩, rfl, rfl,
      fun no => False.elim (no rfl)⟩
  | cons hd rest ih =>
    have b1 : i < 2^64 := by simp at bound; omega
    have inRange : (w s 25).toNat < (w s 24).toNat := by
      rw [inv.count, inv.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b1]
      simp
    have first := image ⟨0, by simp⟩
    change s.mem.canRead (slotAt slots (i + 0)) 8 = true ∧
      s.mem.canRead (slotAt slots (i + 0) + 8) 8 = true ∧
      s.mem.read64 (slotAt slots (i + 0)) = hd.1 ∧
      s.mem.read64 (slotAt slots (i + 0) + 8) = hd.2 at first
    simp only [Nat.add_zero] at first
    have p := slotPointerEq inv
    obtain ⟨q, steps, qPC, qm, qs, qsp, qptr, keep⟩ :=
      walkIteration ready pc inRange (p.symm ▸ first.1) (p.symm ▸ first.2.1)
    rw [p, first.2.2.1, first.2.2.2, inv.pn] at steps qPC
    have keep' (r : BitVec 5) (h9 : r ≠ 9#5) (h10 : r ≠ 10#5)
        (h11 : r ≠ 11#5) (h12 : r ≠ 12#5) := keep r h9 h10 h11 h12
    have qi : WalkInvariant q slots packet i (i + (hd :: rest).length) := by
      exact ⟨(keep' 23 (by decide) (by decide) (by decide) (by decide)).trans inv.slots,
        (keep' 22 (by decide) (by decide) (by decide) (by decide)).trans inv.pn,
        (keep' 25 (by decide) (by decide) (by decide) (by decide)).trans inv.cursor,
        (congrArg BitVec.toNat (keep' 24 (by decide) (by decide) (by decide) (by decide))).trans inv.count⟩
    have q21 := keep' 21 (by decide) (by decide) (by decide) (by decide)
    have q26 := keep' 26 (by decide) (by decide) (by decide) (by decide)
    by_cases more : walkAction packet hd.1 hd.2 = .advance
    · rw [more] at qPC
      obtain ⟨m, next, mPC, mm, ms, msp, mi, other⟩ :=
        scanNext (readyTransport ready qm qs) qPC
      have total : i + 1 + rest.length = i + (hd :: rest).length := by simp; omega
      have mi' : WalkInvariant m slots packet (i+1) (i+1+rest.length) := by
        refine ⟨(other 23 (by decide)).trans qi.slots, (other 22 (by decide)).trans qi.pn,
          ?_, ?_⟩
        · rw [mi, qi.cursor, BitVec.ofNat_add]
          rfl
        · rw [other 24 (by decide), qi.count, total]
      have tail : SlotWords m slots (i+1) rest := by
        intro j
        let k : Fin (hd :: rest).length := ⟨j.val+1, by simp [Nat.succ_lt_succ j.isLt]⟩
        have h := image k
        have loc : i + 1 + j.val = i + k.val := by simp [k]; omega
        simpa [mm, qm, loc, k] using h
      obtain ⟨t, tr, tp, tm, ts, tsp, ti, t21, t26, tptr⟩ :=
        ih m (readyTransport ready (mm.trans qm) (ms.trans qs)) mPC (i+1) (total.symm ▸ bound) mi' tail
      simp only [walkPlan, walkEvents, more, if_true]
      refine ⟨t, ?_, tp, tm.trans (mm.trans qm), ts.trans (ms.trans qs), tsp.trans (msp.trans qsp),
        total ▸ ti, t21.trans ((other 21 (by decide)).trans q21),
        t26.trans ((other 26 (by decide)).trans q26), tptr⟩
      simpa only [List.append_assoc] using (steps.append next).append tr
    · simp only [walkPlan, walkEvents, if_neg more, List.append_nil]
      exact ⟨q, steps, qPC, qm, qs, qsp, qi, q21, q26, fun _ => qptr.trans p⟩

end Quic.RecvPN.ARM64
