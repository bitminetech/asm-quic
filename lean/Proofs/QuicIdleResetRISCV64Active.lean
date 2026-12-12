import Expected.QuicIdleResetRISCV64Active
import Proofs.QuicIdleResetRISCV64Deadline

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private theorem floor_equal (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (address c.base 148)) (triple : Word)
    (x5 : s.regs.get? .x5 = some triple) (x7 : s.regs.get? .x7 = some (waitWord c)) :
    ∃ t, Fetched s ([plain c 148] ++
        if triple.toNat < (waitWord c).toNat then [plain c 152] else []) t ∧
      Frame c t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (address c.base 156) ∧
      t.regs.get? .x5 = some (floorPeriod (waitWord c) triple) ∧
      t.regs.get? .x2 = s.regs.get? .x2 := by
  let test := branchResult triple (waitWord c) .BGEU
  let a := branchState c s 152 156 test
  have step := branchAt c e s frame 37 39 0x0072f463 8 (r 5) (r 7) .BGEU triple (waitWord c)
    rfl (.inl rfl) pc (addressAdd c.base 148 8)
    (readX5 _ _ (stageReg c s 37 .x5 (by decide) _ x5))
    (readX7 _ _ (stageReg c s 37 .x7 (by decide) _ x7))
  have spA := branchReg c s 152 156 test .x2 (by decide) (by decide)
  by_cases less : triple.toNat < (waitWord c).toNat
  · have flag : test = false := decide_eq_false (Nat.not_le_of_gt less)
    let t := doneReg c a 38 .x5 (waitWord c)
    have move := addImmediateStep c e a step.2 38 0x00038293 0 (r 7) (r 5) .x5 (waitWord c) (waitWord c)
      rfl (fallPc c s _ _ flag)
      (readX7 _ _ (stageReg c a 38 .x7 (by decide) _
        ((branchReg c s _ _ test .x7 (by decide) (by decide)).trans x7)))
      (by rw [show (0 : BitVec 12).signExtend 64 = 0#64 by rfl, BitVec.add_zero]; rfl) (by decide) (by simp [preserved,ScratchRegister])
    refine ⟨t, ?_, move.2, rfl, regNext c a 38 .x5 _, ?_, ?_⟩
    · rw [if_pos less]
      exact join step.1 move.1
    · rw [floorPeriod, if_pos less]
      exact regValue c a 38 .x5 _ (by decide)
    · exact (regOther c a 38 .x5 _ .x2 (by decide) (by decide) (by decide)).trans spA
  · have flag : test = true := decide_eq_true (Nat.le_of_not_gt less)
    refine ⟨a, ?_, step.2, rfl, takenPc c s _ _ flag, ?_, spA⟩
    · rw [if_neg less]
      exact step.1
    · rw [floorPeriod, if_neg less]
      exact (branchReg c s _ _ test .x5 (by decide) (by decide)).trans x5

private theorem addRound (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word branch : BitVec 32) (rs : regidx) (l p : Word)
    (catAdd : words[j]? = some (word,.RTYPE (r 6,rs,r 5,.ADD)))
    (catBranch : words[j+1]? = some (branch,.BTYPE (BitVec.ofNat 13 (180-4*(j+1)),r 6,r 5,.BLTU)))
    (jBound : 4*(j+1) ≤ 180)
    (disp : (BitVec.ofNat 13 (180-4*(j+1))).signExtend 64 = BitVec.ofNat 64 (180-4*(j+1)))
    (pc : s.regs.get? .PC = some (address c.base (4*j)))
    (lhs : (rX_bits rs).run (staged c s j) = .ok l (staged c s j))
    (rhs : s.regs.get? .x6 = some p) :
    ∃ t, Fetched s [plain c (4*j),plain c (4*(j+1))] t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base (if (checkedAdd l p).isNone then 180 else 4*(j+2))) ∧
      t.regs.get? .x5 = some (l+p) ∧ t.regs.get? .x6 = some p ∧
      t.regs.get? .x7 = s.regs.get? .x7 ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let a := doneReg c s j .x5 (l+p)
  have added := addStep c e s frame j word rs (r 6) (r 5) .x5 l p (l+p)
    catAdd pc lhs (readX6 _ _ (stageReg c s j .x6 (by decide) _ rhs)) rfl (by decide)
    (by simp [preserved,ScratchRegister])
  have a5 := regValue c s j .x5 (l+p) (by decide)
  have a6 := (regOther c s j .x5 (l+p) .x6 (by decide) (by decide) (by decide)).trans rhs
  have next : 4*j+4 = 4*(j+1) := by omega
  have dest : address c.base (4*(j+1)) + (BitVec.ofNat 13 (180-4*(j+1))).signExtend 64 =
      address c.base (4*45) := by rw [disp,addressAdd]; congr 1 <;> omega
  let flag := branchResult (l+p) p .BLTU
  let t := branchState c a (4*(j+1)+4) 180 flag
  have taken := branchAt c e a added.2 (j+1) 45 branch _ (r 5) (r 6) .BLTU (l+p) p
    catBranch (.inr (.inl rfl)) (next ▸ regNext c s j .x5 _) dest
    (readX5 _ _ (stageReg c a (j+1) .x5 (by decide) _ a5))
    (readX6 _ _ (stageReg c a (j+1) .x6 (by decide) _ a6))
  refine ⟨t, join added.1 taken.1, taken.2, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have next' : 4*(j+1)+4 = 4*(j+2) := by omega
    by_cases overflow : (l+p).toNat < p.toNat
    · have yes : flag = true := decide_eq_true overflow
      rw [checkedAdd, if_pos overflow]
      exact takenPc c a _ _ yes
    · have no : flag = false := decide_eq_false overflow
      rw [checkedAdd, if_neg overflow]
      simpa only [next'] using fallPc c a _ _ no
  · exact (branchReg c a _ _ flag .x5 (by decide) (by decide)).trans a5
  · exact (branchReg c a _ _ flag .x6 (by decide) (by decide)).trans a6
  · exact (branchReg c a _ _ flag .x7 (by decide) (by decide)).trans
      (regOther c s j .x5 _ .x7 (by decide) (by decide) (by decide))
  · exact (branchReg c a _ _ flag .x2 (by decide) (by decide)).trans
      (regOther c s j .x5 _ .x2 (by decide) (by decide) (by decide))

theorem active_equal : ActiveExpected := by
  intro c e s pto f pc sp status nonzero ptoSaved idleSaved clockSaved
  let result : Word := if pto.isSome then 0 else 2
  let flag := branchResult result 0 .BNE
  let a := branchState c s 124 180 flag
  have gate := branchAt c e s f 30 45 0x02051e63 60 (r 10) (r 0) .BNE result 0 rfl
    (.inr (.inr (.inr rfl))) pc (addressAdd c.base 120 60)
    (readX10 _ _ (stageReg c s 30 .x10 (by decide) _ status)) rfl
  have aSP : a.regs.get? .x2 = some (frameBase c) :=
    (branchReg c s _ _ flag .x2 (by decide) (by decide)).trans sp
  cases pto with
  | none =>
    obtain ⟨t, run, ft, mt, pt, value, stable⟩ := clamp_equal c e a .idle gate.2
      (takenPc c s _ _ (show flag = true by rfl))
    refine ⟨t, join gate.1 run, ft, mt, pt, ?_, (stable .x2 (by decide) (by decide) (by decide)).trans aSP⟩
    rw [checkedIdle, if_neg nonzero]
    exact value
  | some p =>
    let b := doneReg c a 31 .x6 p
    have pSaved : mappedBytes (liveMap c a) (slot c 6) 8 = p := ptoSaved p rfl
    have step31 := stackLoad c e a gate.2 31 0x03013303 6 48 (r 6) .x6 p p (by decide) rfl
      (fallPc c s _ _ (show flag = false by rfl)) aSP rfl pSaved rfl (by decide) (by simp [preserved,ScratchRegister])
    have bSP := (regOther c a 31 .x6 p .x2 (by decide) (by decide) (by decide)).trans aSP
    let d := doneReg c b 32 .x7 (waitWord c)
    have saveIdle : mappedBytes (liveMap c b) (slot c 4) 8 = waitWord c := idleSaved
    have step32 := stackLoad c e b step31.2 32 0x02013383 4 32 (r 7) .x7 (waitWord c) (waitWord c)
      (by decide) rfl (regNext c a 31 .x6 _) bSP rfl saveIdle rfl (by decide) (by simp [preserved,ScratchRegister])
    have dSP := (regOther c b 32 .x7 (waitWord c) .x2 (by decide) (by decide) (by decide)).trans bSP
    have d6 := (regOther c b 32 .x7 (waitWord c) .x6 (by decide) (by decide) (by decide)).trans
      (regValue c a 31 .x6 p (by decide))
    have d7 := regValue c b 32 .x7 (waitWord c) (by decide)
    obtain ⟨g,run1,fg,mg,pg,g5,g6,g7,gSP⟩ := addRound c e d step32.2 33 0x006302b3 0x0262e663
      (r 6) p p rfl rfl (by decide) rfl (regNext c b 32 .x7 _)
      (readX6 _ _ (stageReg c d 33 .x6 (by decide) _ d6)) d6
    have early := join gate.1 (join step31.1 (join step32.1 run1))
    cases h1 : checkedAdd p p with
    | none =>
      rw [h1] at pg
      obtain ⟨t,run,ft,mt,pt,value,stable⟩ := clamp_equal c e g .idle fg pg
      refine ⟨t, ?_, ft, mt.trans mg, pt, ?_,
        (stable .x2 (by decide) (by decide) (by decide)).trans (gSP.trans dSP)⟩
      · simpa only [activeTrace,h1,List.append_assoc] using join early run
      · simpa only [checkedIdle,if_neg nonzero,bind,Option.bind,h1] using value
    | some double =>
      rw [h1] at pg
      obtain ⟨k,run2,fk,mk,pk,k5,_,k7,kSP⟩ := addRound c e g fg 35 0x006282b3 0x0262e263
        (r 5) (p+p) p rfl rfl (by decide) rfl pg
        (readX5 _ _ (stageReg c g 35 .x5 (by decide) _ g5)) g6
      have eq1 : double = p+p := by
        unfold checkedAdd at h1
        split at h1
        · contradiction
        · exact (Option.some.inj h1).symm
      have head := join early run2
      cases h2 : checkedAdd (p+p) p with
      | none =>
        rw [h2] at pk
        obtain ⟨t,run,ft,mt,pt,value,stable⟩ := clamp_equal c e k .idle fk pk
        refine ⟨t, ?_, ft, mt.trans (mk.trans mg), pt, ?_,
          (stable .x2 (by decide) (by decide) (by decide)).trans (kSP.trans (gSP.trans dSP))⟩
        · simpa only [activeTrace,h1,eq1,h2,List.append_assoc] using join head run
        · simpa only [checkedIdle,if_neg nonzero,bind,Option.bind,h1,eq1,h2] using value
      | some triple =>
        rw [h2] at pk
        have eq2 : triple = (p+p)+p := by
          unfold checkedAdd at h2
          split at h2
          · contradiction
          · exact (Option.some.inj h2).symm
        obtain ⟨n,run3,fn,mn,pn,n5,nSP⟩ := floor_equal c e k fk pk triple (eq2 ▸ k5)
          (k7.trans (g7.trans d7))
        have nClock : mappedBytes (liveMap c n) (slot c 2) 8 = c.clock :=
          (mappedMemEq c n s _ (mn.trans (mk.trans mg))).trans clockSaved
        obtain ⟨t,run,ft,mt,pt,value,tSP,_,_⟩ := sum_equal c e n .idle _ fn pn
          (nSP.trans (kSP.trans (gSP.trans dSP))) n5 nClock
        refine ⟨t, ?_, ft, mt.trans (mn.trans (mk.trans mg)), pt, ?_, tSP⟩
        · simpa only [activeTrace,h1,eq1,h2,List.append_assoc] using join head (join run3 run)
        · simpa only [checkedIdle,if_neg nonzero,bind,Option.bind,h1,eq1,h2,floorPeriod] using value

theorem disabled_equal : DisabledExpected := by
  intro c e s frame pc
  let t := doneReg c s 47 .x5 disabled
  have step := addImmediateStep c e s frame 47 0xfff00293 (-1) (r 0) (r 5) .x5 0 disabled
    rfl pc rfl rfl (by decide) (by simp [preserved,ScratchRegister])
  exact ⟨t, step.1, step.2, rfl, regNext c s 47 .x5 _, regValue c s 47 .x5 _ (by decide),
    regOther c s 47 .x5 _ .x2 (by decide) (by decide) (by decide)⟩

end Quic.IdleReset.RISCV64
