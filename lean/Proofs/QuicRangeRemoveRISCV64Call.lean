import Expected.QuicRangeRemoveRISCV64Call
import Proofs.QuicRangeRemoveRISCV64Iteration

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem straight (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off dest : Nat) (live : Live c s) (known : ScalarRegisters p s)
    (atPC : s.regs.get? .PC = some (c.addr off)) (site : off ∈ scalarSites) (even : off % 2 = 0)
    (evenDest : dest % 2 = 0) (target : scalarNext p (c.addr off) off = c.addr dest) :
    retire.run s = .ok true (put (scalarAfter p (c.addr off)
      (put s .nextPC (c.addr off+BitVec.ofNat 64 (expandedAt off).get!.1)) off) .PC (c.addr dest)) := by
  have align := addr_aligned c plat dest evenDest
  rw [← target] at align
  rw [← target]
  exact scalar_step c plat s p off live known atPC site even align

private theorem initStage (c : RunContext) (s : RAMMachine) (off width : Nat) :
    put s .nextPC (c.addr off + BitVec.ofNat 64 width) = put s .nextPC (c.addr (off+width)) := by
  rw [addr_add]

private theorem keepRegs (p : ScalarInputs) (s t : RAMMachine)
    (known : ScalarRegisters p s)
    (kept : ∀ r, r = .x1 ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 →
      t.regs.get? r = s.regs.get? r) :
    ScalarRegisters p t :=
  ⟨(kept _ (by simp)).trans known.link, (kept _ (by simp)).trans known.space,
    (kept _ (by simp)).trans known.cursor, (kept _ (by simp)).trans known.count,
    (kept _ (by simp)).trans known.first, (kept _ (by simp)).trans known.next,
    (kept _ (by simp)).trans known.source⟩

private theorem movePC (p : ScalarInputs) (s : RAMMachine) (dst : Address) (known : ScalarRegisters p s) :
    ScalarRegisters p (put (put s .nextPC dst) .PC dst) := by
  apply keepRegs _ s _ known
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide))

private theorem jumpPC (p : ScalarInputs) (s : RAMMachine) (fall dst : Address) (known : ScalarRegisters p s) :
    ScalarRegisters p (put (put (put s .nextPC fall) .nextPC dst) .PC dst) := by
  simpa only using movePC p (put s .nextPC fall) dst (by
    apply keepRegs _ s _ known
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact read_put_other _ _ _ _ (by decide))

private theorem returnScalar (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off : Nat) (live : Live c s) (known : ScalarRegisters p s)
    (atPC : s.regs.get? .PC = some (c.addr off)) (site : off = 58 ∨ off = 62)
    (linkAligned : Sail.BitVec.access p.link 0 = 0#1) :
    retire.run s = .ok true (put (put (put s .nextPC (c.addr (off+2))) .nextPC p.link) .PC p.link) := by
  rcases site with rfl | rfl
  · have h := scalar_step c plat s p 58 live known atPC (by decide) (by decide) linkAligned
    rw [show (expandedAt 58).get!.1 = 2 by rfl, initStage] at h
    exact h
  · have h := scalar_step c plat s p 62 live known atPC (by decide) (by decide) linkAligned
    rw [show (expandedAt 62).get!.1 = 2 by rfl, initStage] at h
    exact h

private theorem reject (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (atPC : s.regs.get? .PC = some (c.addr 60)) (live : Live c s) (known : ScalarRegisters p s)
    (linkAligned : Sail.BitVec.access p.link 0 = 0#1) :
    ∃ t, (retireSteps 2).run s = .ok true t ∧ Returned c t p.link 2 ∧ t.mem = s.mem := by
  let s1 := advance s (c.addr 62) .x10 2
  let q := {p with space := 2}
  have l1 : Live c s1 := advanceLive c live _ _ _ (by simp [ScratchRegister])
  have k1 : ScalarRegisters q s1 := by
    obtain ⟨a,_,d,e,f,g,h⟩ := known
    constructor <;> simp [q,s1,advance,put,Std.ExtDHashMap.get?_insert,a,d,e,f,g,h]
  let t := put (put (put s1 .nextPC (c.addr 64)) .nextPC p.link) .PC p.link
  have k2 : ScalarRegisters q t := jumpPC q s1 _ _ k1
  have r1 : retire.run s = .ok true s1 := by
    have h := straight c plat s p 60 62 live known atPC (by decide) (by decide) (by decide) (addr_add c 60 2)
    rw [show (expandedAt 60).get!.1 = 2 by rfl, initStage] at h
    exact h
  have r2 : retire.run s1 = .ok true t :=
    returnScalar c plat s1 q 62 l1 k1 (read_put _ _ _) (Or.inr rfl) linkAligned
  refine ⟨t, ?_, ⟨read_put _ _ _, k2.space, pcLive c (stagedLive c (stagedLive c l1 _) _) _, k2.link⟩, rfl⟩
  rw [retireSteps_succ _ r1, retireSteps_succ _ r2]
  rfl

set_option linter.unusedSimpArgs false in
theorem exit : ExitExpected := by
  intro c p s n plat before positive small
  let nWord := BitVec.ofNat 64 n
  let p1 := {p with next := nWord}
  let p3 := {p1 with count := nWord-1}
  let p5 := {p3 with space := 0}
  have nextWord : p.cursor+1 = nWord := by
    rw [before.cursor]
    change BitVec.ofNat 64 (n-1)+BitVec.ofNat 64 1 = nWord
    rw [← BitVec.ofNat_add, show n-1+1 = n by omega]
  have again : p1.count.toNat ≤ p1.next.toNat := by
    simp [p1, nWord, before.count]
  let s1 := advance s (c.addr 22) .x14 nWord
  let s2 := put (put (put s1 .nextPC (c.addr 26)) .nextPC (c.addr 52)) .PC (c.addr 52)
  let s3 := advance s2 (c.addr 54) .x12 (nWord-1)
  let s4 := put (patchWord (put s3 .nextPC (c.addr 56)) (c.physical (c.space+72)) (nWord-1)) .PC (c.addr 56)
  let s5 := advance s4 (c.addr 58) .x10 0
  let t := put (put (put s5 .nextPC (c.addr 60)) .nextPC p.link) .PC p.link
  have l1 : Live c s1 := advanceLive c before.live _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := pcLive c (stagedLive c (stagedLive c l1 _) _) _
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have l4 : Live c s4 := pcLive c (wordLive c plat (stagedLive c l3 _) _ _ (Or.inl rfl)) _
  have l5 : Live c s5 := advanceLive c l4 _ _ _ (by simp [ScratchRegister])
  have lt : Live c t := pcLive c (stagedLive c (stagedLive c l5 _) _) _
  have k1 : ScalarRegisters p1 s1 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := before.regs
    constructor <;> simp [p1,s1,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k2 : ScalarRegisters p1 s2 := jumpPC p1 s1 _ _ k1
  have k3 : ScalarRegisters p3 s3 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k2
    constructor <;> simp [p3,s3,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k4 : ScalarRegisters p3 s4 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k3
    constructor <;> simp [s4,patchWord_regs,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k5 : ScalarRegisters p5 s5 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k4
    constructor <;> simp [p5,s5,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have kt : ScalarRegisters p5 t := jumpPC p5 s5 _ _ k5
  have r1 : retire.run s = .ok true s1 := by
    have h := straight c plat s p 18 22 before.live before.regs before.pc
      (by decide) (by decide) (by decide) (addr_add c 18 4)
    rw [show (expandedAt 18).get!.1 = 4 by rfl, initStage, scalarAfter, nextWord] at h
    exact h
  have r2 : retire.run s1 = .ok true s2 := by
    have target : scalarNext p1 (c.addr 22) 22 = c.addr 52 := by
      simp only [scalarNext, if_pos again, show c.addr 22+30 = c.addr 52 from addr_add c 22 30]
    have h := straight c plat s1 p1 22 52 l1 k1 (read_put _ _ _) (by decide) (by decide) (by decide) target
    rw [show (expandedAt 22).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos again,
      show c.addr 22+30 = c.addr 52 from addr_add c 22 30] at h
    exact h
  have r3 : retire.run s2 = .ok true s3 := by
    have h := straight c plat s2 p1 52 54 l2 k2 (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 52 2)
    rw [show (expandedAt 52).get!.1 = 2 by rfl, initStage, scalarAfter] at h
    have old : p1.count = nWord := before.count
    rw [old] at h
    exact h
  have r4 : retire.run s3 = .ok true s4 := by
    have spaceReg : s3.regs.get? .x10 = some c.space := by rw [k3.space, show p3.space = p.space from rfl, before.space]
    exact write_step c plat s3 c.space (nWord-1) 54 2 .x10 .x12 72 rfl rfl l3 (read_put _ _ _)
      rfl (by decide) (by decide) spaceReg (by decide) k3.count (by decide) (Or.inl rfl)
  have r5 : retire.run s4 = .ok true s5 := by
    have h := straight c plat s4 p3 56 58 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 56 2)
    rw [show (expandedAt 56).get!.1 = 2 by rfl, initStage, scalarAfter] at h
    exact h
  have r6 : retire.run s5 = .ok true t :=
    returnScalar c plat s5 p5 58 l5 k5 (read_put _ _ _) (Or.inl rfl) before.linkAligned
  refine ⟨t, ?_, ⟨read_put _ _ _, kt.space, lt, kt.link⟩, rfl⟩
  rw [retireSteps_succ _ r1, retireSteps_succ _ r2, retireSteps_succ _ r3,
    retireSteps_succ _ r4, retireSteps_succ _ r5, retireSteps_succ _ r6]
  rfl

set_option linter.unusedSimpArgs false in
theorem entry : EntryExpected := by
  intro c p before
  let plat := before.live
  let n := (count c).toNat
  let i := (index c).toNat
  let p1 := {p with count := count c}
  let p2 := {p1 with cursor := index c}
  let p3 := {p2 with first := 12}
  let s1 := advance c.initial (c.addr 2) .x12 (count c)
  let s2 := advance s1 (c.addr 4) .x11 (index c)
  let s3 := advance s2 (c.addr 6) .x13 12
  have live0 : Live c c.initial := frame_refl _ _
  have l1 : Live c s1 := advanceLive c live0 _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := advanceLive c l1 _ _ _ (by simp [ScratchRegister])
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have k1 : ScalarRegisters p1 s1 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := before.regs
    constructor <;> simp [p1,s1,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k2 : ScalarRegisters p2 s2 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k1
    constructor <;> simp [p2,s2,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k3 : ScalarRegisters p3 s3 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k2
    constructor <;> simp [p3,s3,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have r1 : retire.run c.initial = .ok true s1 := by
    have avail : c.initial.regs.get? .x10 = some c.space := by rw [before.regs.space, before.space]
    exact read_step c plat c.initial c.space 0 2 .x10 .x12 72 rfl rfl live0 before.pc
      rfl (by decide) (by decide) avail (by decide) (Or.inr (Or.inl rfl))
  have r2 : retire.run s1 = .ok true s2 := by
    have avail : s1.regs.get? .x11 = some c.indexPtr := by
      rw [k1.cursor, show p1.cursor = p.cursor from rfl, before.indexPtr]
    have zero : c.indexPtr + (0 : Address) = c.indexPtr := BitVec.add_zero _
    have word : wordAt c s1 (c.indexPtr+0) = index c := by
      unfold s1 advance
      rw [zero, wordAt_put, wordAt_put, wordAt_put]
      rfl
    have h := read_step c plat s1 c.indexPtr 2 2 .x11 .x11 0 rfl rfl l1 (read_put _ _ _)
      rfl (by decide) (by decide) avail (by decide) (Or.inl zero)
    rw [word] at h
    exact h
  have r3 : retire.run s2 = .ok true s3 := by
    have h := straight c plat s2 p2 4 6 l2 k2 (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 4 2)
    rw [show (expandedAt 4).get!.1 = 2 by rfl, initStage, scalarAfter] at h
    exact h
  change (if 12 < n then _ else if n ≤ i then _ else _)
  by_cases oversized : 12 < n
  · rw [if_pos oversized]
    let s4 := put (put (put s3 .nextPC (c.addr 10)) .nextPC (c.addr 60)) .PC (c.addr 60)
    have l4 : Live c s4 := pcLive c (stagedLive c (stagedLive c l3 _) _) _
    have k4 : ScalarRegisters p3 s4 := jumpPC p3 s3 _ _ k3
    have cond : p3.first.toNat < p3.count.toNat := oversized
    have tgt : scalarNext p3 (c.addr 6) 6 = c.addr 60 := by
      simp only [scalarNext, if_pos cond, show c.addr 6+54 = c.addr 60 from addr_add c 6 54]
    have r4 : retire.run s3 = .ok true s4 := by
      have h := straight c plat s3 p3 6 60 l3 k3 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
      rw [show (expandedAt 6).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos cond,
        show c.addr 6+54 = c.addr 60 from addr_add c 6 54] at h
      exact h
    obtain ⟨t, steps, done, mem⟩ := reject c plat s4 p3 (read_put _ _ _) l4 k4 before.linkAligned
    exact ⟨t, by rw [retireSteps_succ _ r1, retireSteps_succ _ r2, retireSteps_succ _ r3, retireSteps_succ _ r4, steps],
      done, mem⟩
  · rw [if_neg oversized]
    let s4 := put (put s3 .nextPC (c.addr 10)) .PC (c.addr 10)
    have l4 : Live c s4 := pcLive c (stagedLive c l3 _) _
    have k4 : ScalarRegisters p3 s4 := movePC p3 s3 _ k3
    have cond : ¬ p3.first.toNat < p3.count.toNat := oversized
    have tgt : scalarNext p3 (c.addr 6) 6 = c.addr 10 := by
      simp only [scalarNext, if_neg cond, show c.addr 6+4 = c.addr 10 from addr_add c 6 4]
    have r4 : retire.run s3 = .ok true s4 := by
      have h := straight c plat s3 p3 6 10 l3 k3 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
      rw [show (expandedAt 6).get!.1 = 4 by rfl, initStage, scalarAfter, if_neg cond] at h
      exact h
    by_cases past : n ≤ i
    · rw [if_pos past]
      let s5 := put (put (put s4 .nextPC (c.addr 14)) .nextPC (c.addr 60)) .PC (c.addr 60)
      have l5 : Live c s5 := pcLive c (stagedLive c (stagedLive c l4 _) _) _
      have k5 : ScalarRegisters p3 s5 := jumpPC p3 s4 _ _ k4
      have cond2 : p3.count.toNat ≤ p3.cursor.toNat := past
      have tgt5 : scalarNext p3 (c.addr 10) 10 = c.addr 60 := by
        simp only [scalarNext, if_pos cond2, show c.addr 10+50 = c.addr 60 from addr_add c 10 50]
      have r5 : retire.run s4 = .ok true s5 := by
        have h := straight c plat s4 p3 10 60 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) tgt5
        rw [show (expandedAt 10).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos cond2,
          show c.addr 10+50 = c.addr 60 from addr_add c 10 50] at h
        exact h
      obtain ⟨t, steps, done, mem⟩ := reject c plat s5 p3 (read_put _ _ _) l5 k5 before.linkAligned
      exact ⟨t, by rw [retireSteps_succ _ r1, retireSteps_succ _ r2, retireSteps_succ _ r3,
        retireSteps_succ _ r4, retireSteps_succ _ r5, steps], done, mem⟩
    · rw [if_neg past]
      let q := {p3 with first := c.space+80}
      let s5 := put (put s4 .nextPC (c.addr 14)) .PC (c.addr 14)
      let s6 := advance s5 (c.addr 18) .x13 (c.space+80)
      have l5 : Live c s5 := pcLive c (stagedLive c l4 _) _
      have l6 : Live c s6 := advanceLive c l5 _ _ _ (by simp [ScratchRegister])
      have k5 : ScalarRegisters p3 s5 := movePC p3 s4 _ k4
      have k6 : ScalarRegisters q s6 := by
        obtain ⟨a,b,d,e,f,g,h⟩ := k5
        constructor <;> simp [q,s6,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
      have cond2 : ¬ p3.count.toNat ≤ p3.cursor.toNat := past
      have tgt5 : scalarNext p3 (c.addr 10) 10 = c.addr 14 := by
        simp only [scalarNext, if_neg cond2, show c.addr 10+4 = c.addr 14 from addr_add c 10 4]
      have r5 : retire.run s4 = .ok true s5 := by
        have h := straight c plat s4 p3 10 14 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) tgt5
        rw [show (expandedAt 10).get!.1 = 4 by rfl, initStage, scalarAfter, if_neg cond2] at h
        exact h
      have r6 : retire.run s5 = .ok true s6 := by
        have h := straight c plat s5 p3 14 18 l5 k5 (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 14 4)
        rw [show (expandedAt 14).get!.1 = 4 by rfl, initStage, scalarAfter,
          show p3.space = c.space from before.space] at h
        exact h
      refine ⟨s6, q, ?_, ⟨read_put _ _ _, l6, k6, before.linkAligned, before.space, ?_, ?_, rfl⟩, rfl, rfl⟩
      · rw [retireSteps_succ _ r1, retireSteps_succ _ r2, retireSteps_succ _ r3,
          retireSteps_succ _ r4, retireSteps_succ _ r5, retireSteps_succ _ r6]
        rfl
      · exact (BitVec.ofNat_toNat 64 (index c)).symm
      · exact (BitVec.ofNat_toNat 64 (count c)).symm

theorem patchWord_mem_eq (s t : RAMMachine) (physical value : Address) (h : s.mem = t.mem) :
    (patchWord s physical value).mem = (patchWord t physical value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, h]

private theorem copyState_mem_eq (c : RunContext) (s t : RAMMachine) (i : Nat) (h : s.mem = t.mem) :
    (copyState c s i).mem = (copyState c t i).mem := by
  simp only [copyState, wordAt_mem_eq c s t _ h]
  apply patchWord_mem_eq
  exact patchWord_mem_eq _ _ _ _ h

private theorem copyLoop_succ (c : RunContext) (s : RAMMachine) (i fuel : Nat) :
    copyLoop c s i (fuel+1) = copyLoop c (copyState c s i) (i+1) fuel := by
  unfold copyLoop
  rfl

private theorem copyLoop_mem_eq (c : RunContext) (s t : RAMMachine) (i fuel : Nat) (h : s.mem = t.mem) :
    (copyLoop c s i fuel).mem = (copyLoop c t i fuel).mem := by
  induction fuel generalizing s t i with
  | zero => exact h
  | succ fuel ih =>
    rw [copyLoop_succ c s i fuel, copyLoop_succ c t i fuel]
    exact ih (copyState c s i) (copyState c t i) (i+1) (copyState_mem_eq c s t i h)

private theorem retireSteps_add {s t : RAMMachine} (before after : Nat)
    (ran : (retireSteps before).run s = .ok true t) :
    (retireSteps (before+after)).run s = (retireSteps after).run t := by
  induction before generalizing s with
  | zero =>
    change EStateM.Result.ok true s = .ok true t at ran
    simp only [EStateM.Result.ok.injEq, true_and] at ran
    simp [ran]
  | succ before ih =>
    cases h : retire.run s with
    | error e u =>
      change (do let yes ← retire; if yes then retireSteps before else pure false).run s = _ at ran
      simp only [run_bind, h] at ran
      contradiction
    | ok flag mid =>
      cases flag
      · change (do let yes ← retire; if yes then retireSteps before else pure false).run s = _ at ran
        simp only [run_bind, h, Bool.false_eq_true, if_false, run_pure] at ran
        simp only [EStateM.Result.ok.injEq, Bool.false_eq_true, false_and] at ran
      · have old := retireSteps_succ before h
        rw [old] at ran
        rw [show before+1+after = (before+after)+1 by omega, retireSteps_succ _ h]
        exact ih ran

private theorem loop (c : RunContext) (plat : Platform c) (fuel i n : Nat)
    (s : RAMMachine) (p : ScalarInputs) (head : LoopHead c p s i n)
    (small : n ≤ 12) (finish : i+fuel = n-1) :
    ∃ t q, (retireSteps (10*fuel)).run s = .ok true t ∧ LoopHead c q t (n-1) n ∧
      q.link = p.link ∧ t.mem = (copyLoop c s i fuel).mem := by
  induction fuel generalizing i s p with
  | zero =>
    have hi : i = n-1 := by omega
    subst i
    exact ⟨s, p, rfl, head, rfl, rfl⟩
  | succ fuel ih =>
    obtain ⟨u, q, first, next, link, mem⟩ := iteration c s p i n plat head small (by omega)
    obtain ⟨t, r, rest, tail, target, contents⟩ := ih (i+1) u q next (by omega)
    have sequence : (retireSteps (10 * (fuel+1))).run s = .ok true t := by
      rw [show 10*(fuel+1) = 10 + 10*fuel by omega, retireSteps_add 10 (10*fuel) first]
      exact rest
    refine ⟨t, r, sequence, tail, target.trans link, contents.trans ?_⟩
    rw [copyLoop_succ c s i fuel]
    exact copyLoop_mem_eq c u (copyState c s i) (i+1) fuel mem

theorem call : CallExpected := by
  intro c p before
  let n := (count c).toNat
  let i := (index c).toNat
  have start := entry c p before
  change (if 12 < n then _ else if n ≤ i then _ else _) at start
  by_cases large : 12 < n
  · rw [if_pos large] at start
    obtain ⟨t, steps, returned, mem⟩ := start
    have countSteps : callSteps c = 6 := if_pos large
    have invalid : ¬ (n ≤ 12 ∧ i < n) := by omega
    have status : Quic.RangeRemove.status n i = 2 := by
      simp [Quic.RangeRemove.status, Quic.RangeRemove.capacity, invalid]
    refine ⟨t, countSteps ▸ steps, by omega, ?_, ?_⟩
    · change Returned c t p.link (Quic.RangeRemove.status n i).toBitVec
      rw [status]
      exact returned
    · unfold callRAM
      rw [if_neg invalid]
      exact mem
  · rw [if_neg large] at start
    by_cases past : n ≤ i
    · rw [if_pos past] at start
      obtain ⟨t, steps, returned, mem⟩ := start
      have countSteps : callSteps c = 7 := by
        unfold callSteps
        rw [if_neg large, if_pos past]
      have invalid : ¬ (n ≤ 12 ∧ i < n) := by omega
      have status : Quic.RangeRemove.status n i = 2 := by
        simp [Quic.RangeRemove.status, Quic.RangeRemove.capacity, invalid]
      refine ⟨t, countSteps ▸ steps, by omega, ?_, ?_⟩
      · change Returned c t p.link (Quic.RangeRemove.status n i).toBitVec
        rw [status]
        exact returned
      · unfold callRAM
        rw [if_neg invalid]
        exact mem
    · rw [if_neg past] at start
      obtain ⟨u, q, first, head, link, initialMem⟩ := start
      have wf : n ≤ 12 ∧ i < n := ⟨by omega, by omega⟩
      let fuel := n - 1 - i
      obtain ⟨v, r, middle, loopHead, link2, mem⟩ :=
        loop c before.live fuel i n u q head wf.1 (by dsimp [fuel]; omega)
      obtain ⟨t, last, returned, finalMem⟩ :=
        exit c r v n before.live loopHead (by omega) wf.1
      have countSteps : callSteps c = 6+10*fuel+6 := by
        unfold callSteps
        rw [if_neg large, if_neg past]
        change 12+10*fuel = _
        omega
      have bound : callSteps c ≤ 122 := by
        rw [countSteps]
        dsimp [fuel]
        omega
      have status : Quic.RangeRemove.status n i = 0 := by
        simp [Quic.RangeRemove.status, Quic.RangeRemove.capacity, wf]
      refine ⟨t, ?_, bound, ?_, ?_⟩
      · rw [countSteps, show 6+10*fuel+6 = 6+(10*fuel+6) by omega,
          retireSteps_add 6 _ first, retireSteps_add (10*fuel) 6 middle]
        exact last
      · change Returned c t p.link (Quic.RangeRemove.status n i).toBitVec
        rw [status, ← link, ← link2]
        exact returned
      · unfold callRAM
        rw [if_pos wf]
        refine finalMem.trans ?_
        have nWord : BitVec.ofNat 64 n = count c := BitVec.ofNat_toNat 64 (count c)
        rw [nWord]
        exact patchWord_mem_eq _ _ _ _ (mem.trans (copyLoop_mem_eq c u c.initial i fuel initialMem))

end Quic.RangeRemove.RISCV64
