import Proofs.RISCV64ResidentWord
import Expected.QuicRangeInsertRISCV64Entry
import Proofs.QuicRangeInsertRISCV64Iteration

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false in
theorem terminal (c : RunContext) (p : ScalarInputs) (s : RAMMachine) (error : Bool)
    (plat : Platform c) (live : Live c s) (known : ScalarRegisters p s)
    (pc : s.regs.get? .PC = some (c.addr (if error then 84 else 80)))
    (aligned : Sail.BitVec.access p.link 0 = 0#1) :
    ∃ t, Traced c (if error then rejectTrace c else discardTrace c) s t ∧
      Returned c t p.link (if error then 2 else 0) ∧ t.mem = s.mem := by
  cases error with
  | false =>
    let q := {p with space := 0}
    let v := advance s (c.addr 82) .x10 0
    let t := put (put (put v .nextPC (c.addr 84)) .nextPC p.link) .PC p.link
    have lv : Live c v := advanceLive c live _ _ _ (by simp [ScratchRegister])
    obtain ⟨a,b,d,e,f,g,h⟩ := known
    have kv : ScalarRegisters q v := by
      constructor <;> simp [q,v,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
    have r₁ : retire.run s = .ok true v :=
      scalarAt c plat s p 80 2 82 live ⟨a,b,d,e,f,g,h⟩ pc (by decide) (by decide) (by decide) rfl (addr_add c 80 2)
    have r₂ : retire.run v = .ok true t := by
      simpa only [scalarAfter, scalarNext, q, t, addr_add] using
        scalar_step c plat v q 82 lv kv (read_put _ _ _) (by decide) (by decide) aligned
    refine ⟨t, trace_cons 80 _ (by decide) r₁ pc rfl
      (trace_cons 82 _ (by decide) r₂ (read_put _ _ _) rfl (.nil _)), ?_, rfl⟩
    exact ⟨read_put _ _ _, by simp [t,v,advance,put,Std.ExtDHashMap.get?_insert],
      pcLive c (stagedLive c (stagedLive c lv _) _) _⟩
  | true =>
    let q := {p with space := 2}
    let v := advance s (c.addr 86) .x10 2
    let t := put (put (put v .nextPC (c.addr 88)) .nextPC p.link) .PC p.link
    have lv : Live c v := advanceLive c live _ _ _ (by simp [ScratchRegister])
    obtain ⟨a,b,d,e,f,g,h⟩ := known
    have kv : ScalarRegisters q v := by
      constructor <;> simp [q,v,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
    have r₁ : retire.run s = .ok true v :=
      scalarAt c plat s p 84 2 86 live ⟨a,b,d,e,f,g,h⟩ pc (by decide) (by decide) (by decide) rfl (addr_add c 84 2)
    have r₂ : retire.run v = .ok true t := by
      simpa only [scalarAfter, scalarNext, q, t, addr_add] using
        scalar_step c plat v q 86 lv kv (read_put _ _ _) (by decide) (by decide) aligned
    refine ⟨t, trace_cons 84 _ (by decide) r₁ pc rfl
      (trace_cons 86 _ (by decide) r₂ (read_put _ _ _) rfl (.nil _)), ?_, rfl⟩
    exact ⟨read_put _ _ _, by simp [t,v,advance,put,Std.ExtDHashMap.get?_insert],
      pcLive c (stagedLive c (stagedLive c lv _) _) _⟩

theorem movePC (s : RAMMachine) (p : ScalarInputs) (known : ScalarRegisters p s) (next target : Address) :
    ScalarRegisters p (put (put (put s .nextPC next) .nextPC target) .PC target) := by
  obtain ⟨a,b,d,e,f,g,h⟩ := known
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]

theorem advancePC (s : RAMMachine) (p : ScalarInputs) (known : ScalarRegisters p s) (target : Address) :
    ScalarRegisters p (put (put s .nextPC target) .PC target) := by
  obtain ⟨a,b,d,e,f,g,h⟩ := known
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]

set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry : EntryExpected := by
  intro c p en n i
  let s := c.initial
  let plat := en.platform
  let p₁ := {p with count := count c}
  let p₂ := {p₁ with index := index c}
  let p₃ := {p₂ with first := 12}
  let s₁ := advance s (c.addr 2) .x13 (count c)
  let s₂ := advance s₁ (c.addr 4) .x11 (index c)
  let s₃ := advance s₂ (c.addr 6) .x14 12
  let s₄ := put (put s₃ .nextPC (c.addr 10)) .PC (c.addr 10)
  let s₅ := put (put s₄ .nextPC (c.addr 14)) .PC (c.addr 14)
  let s₆ := put (put s₅ .nextPC (c.addr 18)) .PC (c.addr 18)
  have l₀ : Live c s := resident_refl _ _
  have l₁ : Live c s₁ := advanceLive c l₀ _ _ _ (by simp [ScratchRegister])
  have l₂ : Live c s₂ := advanceLive c l₁ _ _ _ (by simp [ScratchRegister])
  have l₃ : Live c s₃ := advanceLive c l₂ _ _ _ (by simp [ScratchRegister])
  have l₄ : Live c s₄ := pcLive c (stagedLive c l₃ _) _
  have l₅ : Live c s₅ := pcLive c (stagedLive c l₄ _) _
  have l₆ : Live c s₆ := pcLive c (stagedLive c l₅ _) _
  have k₁ : ScalarRegisters p₁ s₁ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := en.regs
    constructor <;> simp [p₁,s₁,s,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₂ : ScalarRegisters p₂ s₂ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₁
    constructor <;> simp [p₂,p₁,s₂,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₃ : ScalarRegisters p₃ s₃ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₂
    constructor <;> simp [p₃,p₂,p₁,s₃,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₄ : ScalarRegisters p₃ s₄ := advancePC _ _ k₃ _
  have k₅ : ScalarRegisters p₃ s₅ := advancePC _ _ k₄ _
  have k₆ : ScalarRegisters p₃ s₆ := advancePC _ _ k₅ _
  have spc : s.regs.get? .x10 = some c.space := by rw [← en.space]; exact en.regs.space
  have idx : s₁.regs.get? .x11 = some c.indexPtr := by rw [← en.indexPtr]; exact k₁.index
  have pc : s.regs.get? .PC = some (c.addr 0) := by simpa [RunContext.addr] using en.pc
  have r₁ : retire.run s = .ok true s₁ :=
    read_step c plat s c.space 0 2 .x10 .x13 72 rfl rfl l₀ pc rfl (by decide) (by decide) spc
      (by decide) (.inr (.inr (.inl rfl)))
  have r₂ : retire.run s₁ = .ok true s₂ := by
    have h := read_step c plat s₁ c.indexPtr 2 2 .x11 .x11 0 rfl rfl l₁ (read_put _ _ _) rfl
      (by decide) (by decide) idx (by decide) (.inl (BitVec.add_zero _))
    rw [show c.indexPtr + (0 : Address) = c.indexPtr from BitVec.add_zero _] at h
    exact h
  have r₃ : retire.run s₂ = .ok true s₃ :=
    scalarAt c plat s₂ p₂ 4 2 6 l₂ k₂ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 4 2)
  have prefixRun {es t} (tail : Traced c es s₃ t) :
      Traced c ([event c 0 (some (.read (c.space+72))), event c 2 (some (.read c.indexPtr)), event c 4] ++ es) s t :=
    trace_cons 0 _ (by decide) r₁ pc (by simp [observe,spc])
      (trace_cons 2 _ (by decide) r₂ (read_put _ _ _) (by simp [observe,idx])
        (trace_cons 4 _ (by decide) r₃ (read_put _ _ _) rfl tail))
  by_cases high : 12 < n
  · let error := put (put (put s₃ .nextPC (c.addr 10)) .nextPC (c.addr 84)) .PC (c.addr 84)
    have high₁ : p₃.first.toNat < p₃.count.toNat := high
    have jump : scalarNext p₃ (c.addr 6) 6 = c.addr 84 := by
      simp only [scalarNext, if_pos high₁]
      exact addr_add c 6 78
    have r₄ : retire.run s₃ = .ok true error := by
      simpa only [scalarAfter, if_pos high₁, show c.addr 6 + 78 = c.addr 84 from addr_add c 6 78, error] using
        scalarAt c plat s₃ p₃ 6 4 84 l₃ k₃ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
    obtain ⟨t, run, returned, mem⟩ := terminal c p₃ error true plat
      (pcLive c (stagedLive c (stagedLive c l₃ _) _) _) (movePC _ _ k₃ _ _) (read_put _ _ _) en.linkAligned
    have inactive : ¬ (n ≤ 12 ∧ i ≤ n ∧ i < 12) := by omega
    have invalid : ¬ Quic.RangeInsert.valid n i := fun h => Nat.not_lt_of_ge h.1 high
    rw [if_neg inactive]
    refine ⟨t, ?_, ?_, mem⟩
    · unfold entryTrace
      rw [if_pos high]
      exact prefixRun (trace_cons 6 _ (by decide) r₄ (read_put _ _ _) rfl run)
    · simpa only [Quic.RangeInsert.status, if_neg invalid, p₃, p₂, p₁] using returned
  · have high₁ : ¬ p₃.first.toNat < p₃.count.toNat := high
    have r₄ : retire.run s₃ = .ok true s₄ := by
      have jump : scalarNext p₃ (c.addr 6) 6 = c.addr 10 := by
        simp only [scalarNext, if_neg high₁]
        exact addr_add c 6 4
      simpa only [scalarAfter, if_neg high₁, s₄] using
        scalarAt c plat s₃ p₃ 6 4 10 l₃ k₃ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
    by_cases past : n < i
    · let error := put (put (put s₄ .nextPC (c.addr 14)) .nextPC (c.addr 84)) .PC (c.addr 84)
      have past₁ : p₃.count.toNat < p₃.index.toNat := past
      have jump : scalarNext p₃ (c.addr 10) 10 = c.addr 84 := by
        simp only [scalarNext, if_pos past₁]
        exact addr_add c 10 74
      have r₅ : retire.run s₄ = .ok true error := by
        simpa only [scalarAfter, if_pos past₁, show c.addr 10 + 74 = c.addr 84 from addr_add c 10 74, error] using
          scalarAt c plat s₄ p₃ 10 4 84 l₄ k₄ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
      obtain ⟨t, run, returned, mem⟩ := terminal c p₃ error true plat
        (pcLive c (stagedLive c (stagedLive c l₄ _) _) _) (movePC _ _ k₄ _ _) (read_put _ _ _) en.linkAligned
      have inactive : ¬ (n ≤ 12 ∧ i ≤ n ∧ i < 12) := by omega
      have invalid : ¬ Quic.RangeInsert.valid n i := fun h => Nat.not_lt_of_ge h.2 past
      rw [if_neg inactive]
      refine ⟨t, ?_, ?_, mem⟩
      · unfold entryTrace
        rw [if_neg high, if_pos past]
        exact prefixRun (trace_cons 6 _ (by decide) r₄ (read_put _ _ _) rfl
          (trace_cons 10 _ (by decide) r₅ (read_put _ _ _) rfl run))
      · simpa only [Quic.RangeInsert.status, if_neg invalid, p₃, p₂, p₁] using returned
    · have past₁ : ¬ p₃.count.toNat < p₃.index.toNat := past
      have r₅ : retire.run s₄ = .ok true s₅ := by
        have jump : scalarNext p₃ (c.addr 10) 10 = c.addr 14 := by
          simp only [scalarNext, if_neg past₁]
          exact addr_add c 10 4
        simpa only [scalarAfter, if_neg past₁, s₅] using
          scalarAt c plat s₄ p₃ 10 4 14 l₄ k₄ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
      have valid : Quic.RangeInsert.valid n i := ⟨Nat.le_of_not_gt high, Nat.le_of_not_gt past⟩
      by_cases fullAppend : i = 12
      · let drop := put (put (put s₅ .nextPC (c.addr 18)) .nextPC (c.addr 80)) .PC (c.addr 80)
        have full₁ : p₃.index = p₃.first := BitVec.eq_of_toNat_eq fullAppend
        have jump : scalarNext p₃ (c.addr 14) 14 = c.addr 80 := by
          simp only [scalarNext, if_pos full₁]
          exact addr_add c 14 66
        have r₆ : retire.run s₅ = .ok true drop := by
          simpa only [scalarAfter, if_pos full₁, show c.addr 14 + 66 = c.addr 80 from addr_add c 14 66, drop] using
            scalarAt c plat s₅ p₃ 14 4 80 l₅ k₅ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
        obtain ⟨t, run, returned, mem⟩ := terminal c p₃ drop false plat
          (pcLive c (stagedLive c (stagedLive c l₅ _) _) _) (movePC _ _ k₅ _ _) (read_put _ _ _) en.linkAligned
        have inactive : ¬ (n ≤ 12 ∧ i ≤ n ∧ i < 12) := by omega
        rw [if_neg inactive]
        refine ⟨t, ?_, ?_, mem⟩
        · unfold entryTrace
          rw [if_neg high, if_neg past, if_pos fullAppend]
          exact prefixRun (trace_cons 6 _ (by decide) r₄ (read_put _ _ _) rfl
            (trace_cons 10 _ (by decide) r₅ (read_put _ _ _) rfl
              (trace_cons 14 _ (by decide) r₆ (read_put _ _ _) rfl run)))
        · simpa only [Quic.RangeInsert.status, if_pos valid, p₃, p₂, p₁] using returned
      · have full₁ : p₃.index ≠ p₃.first := fun h => fullAppend (congrArg BitVec.toNat h)
        have r₆ : retire.run s₅ = .ok true s₆ := by
          have jump : scalarNext p₃ (c.addr 14) 14 = c.addr 18 := by
            simp only [scalarNext, if_neg full₁]
            exact addr_add c 14 4
          simpa only [scalarAfter, if_neg full₁, s₆] using
            scalarAt c plat s₅ p₃ 14 4 18 l₅ k₅ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
        have choose : ∃ u, Traced c ([event c 18] ++ (if n = 12 then [event c 22] else [])) s₆ u ∧
            Live c u ∧ u.regs.get? .PC = some (c.addr 24) ∧
            ScalarRegisters {p₃ with count := BitVec.ofNat 64 (cursorStart c)} u ∧
            u.regs.get? .x12 = some c.pnPtr ∧ u.mem = s.mem := by
          have pn : s₆.regs.get? .x12 = some c.pnPtr := by
            simp [s₆,s₅,s₄,s₃,s₂,s₁,advance,s,put,Std.ExtDHashMap.get?_insert,en.pnPtr]
          by_cases fullCount : n = 12
          · let mid := put (put s₆ .nextPC (c.addr 22)) .PC (c.addr 22)
            let u := advance mid (c.addr 24) .x13 (count c - 1)
            have notBelow : ¬ p₃.count.toNat < p₃.first.toNat := by change ¬ n < 12; omega
            have jump : scalarNext p₃ (c.addr 18) 18 = c.addr 22 := by
              simp only [scalarNext, if_neg notBelow]
              exact addr_add c 18 4
            have r₇ : retire.run s₆ = .ok true mid := by
              simpa only [scalarAfter, if_neg notBelow, mid] using
                scalarAt c plat s₆ p₃ 18 4 22 l₆ k₆ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
            have lm : Live c mid := pcLive c (stagedLive c l₆ _) _
            have km : ScalarRegisters p₃ mid := advancePC _ _ k₆ _
            have r₈ : retire.run mid = .ok true u :=
              scalarAt c plat mid p₃ 22 2 24 lm km (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 22 2)
            have cv : count c - 1 = BitVec.ofNat 64 (cursorStart c) := by
              have countEq : count c = 12 := BitVec.eq_of_toNat_eq fullCount
              simp [cursorStart, countEq]
            refine ⟨u, ?_, advanceLive c lm _ _ _ (by simp [ScratchRegister]), read_put _ _ _, ?_, ?_, rfl⟩
            · rw [if_pos fullCount]
              exact trace_cons 18 _ (by decide) r₇ (read_put _ _ _) rfl
                (trace_cons 22 _ (by decide) r₈ (read_put _ _ _) rfl (.nil _))
            · obtain ⟨a,b,d,e,f,g,h⟩ := km
              constructor <;> simp [u,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
              exact cv
            · have midPn : mid.regs.get? .x12 = some c.pnPtr := by
                simp [mid,put,Std.ExtDHashMap.get?_insert,pn]
              exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans midPn
          · let u := put (put (put s₆ .nextPC (c.addr 22)) .nextPC (c.addr 24)) .PC (c.addr 24)
            have below : p₃.count.toNat < p₃.first.toNat := by change n < 12; omega
            have jump : scalarNext p₃ (c.addr 18) 18 = c.addr 24 := by
              simp only [scalarNext, if_pos below]
              exact addr_add c 18 6
            have r₇ : retire.run s₆ = .ok true u := by
              simpa only [scalarAfter, if_pos below, show c.addr 18 + 6 = c.addr 24 from addr_add c 18 6, u] using
                scalarAt c plat s₆ p₃ 18 4 24 l₆ k₆ (read_put _ _ _) (by decide) (by decide) (by decide) rfl jump
            have cv : count c = BitVec.ofNat 64 (cursorStart c) := by
              have small : n ≤ 11 := by omega
              unfold cursorStart
              rw [Nat.min_eq_left small, BitVec.ofNat_toNat]
              rfl
            refine ⟨u, ?_, pcLive c (stagedLive c (stagedLive c l₆ _) _) _, read_put _ _ _, ?_, ?_, rfl⟩
            · rw [if_neg fullCount]
              exact trace_cons 18 _ (by decide) r₇ (read_put _ _ _) rfl (.nil _)
            · obtain ⟨a,b,d,e,f,g,h⟩ := movePC _ _ k₆ (c.addr 22) (c.addr 24)
              constructor <;> simp [u,a,b,d,e,f,g,h,p₃,p₂,p₁,cv]
            · simp [u,put,Std.ExtDHashMap.get?_insert,pn]
        obtain ⟨u, run, lu, pcU, ku, pnU, memU⟩ := choose
        let p₄ := {p₃ with count := BitVec.ofNat 64 (cursorStart c)}
        let p₅ := {p₄ with first := c.space+80}
        let q := {p₅ with cursor := p₅.count}
        let v := advance u (c.addr 26) .x12 (packet c)
        let w := advance v (c.addr 30) .x14 (c.space+80)
        let t := advance w (c.addr 32) .x15 p₅.count
        have lv : Live c v := advanceLive c lu _ _ _ (by simp [ScratchRegister])
        have lw : Live c w := advanceLive c lv _ _ _ (by simp [ScratchRegister])
        have lt : Live c t := advanceLive c lw _ _ _ (by simp [ScratchRegister])
        have kv : ScalarRegisters p₄ v := by
          obtain ⟨a,b,d,e,f,g,h⟩ := ku
          constructor <;> simp [p₄,v,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
        have kw : ScalarRegisters p₅ w := by
          obtain ⟨a,b,d,e,f,g,h⟩ := kv
          constructor <;> simp [p₅,w,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
        have kt : ScalarRegisters q t := by
          obtain ⟨a,b,d,e,f,g,h⟩ := kw
          constructor <;> simp [q,t,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
        have rv : retire.run u = .ok true v := by
          have h := read_step c plat u c.pnPtr 24 2 .x12 .x12 0 rfl rfl lu pcU rfl
            (by decide) (by decide) pnU (by decide) (.inr (.inl (BitVec.add_zero _)))
          rw [show c.pnPtr + (0 : Address) = c.pnPtr from BitVec.add_zero _,
            wordAt_mem_eq c u s c.pnPtr memU] at h
          exact h
        have rw₁ : retire.run v = .ok true w := by
          have eq : p₄.space = c.space := en.space
          simpa only [scalarAfter, eq, w, advance] using
            scalarAt c plat v p₄ 26 4 30 lv kv (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 26 4)
        have rt : retire.run w = .ok true t :=
          scalarAt c plat w p₅ 30 2 32 lw kw (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 30 2)
        have active : n ≤ 12 ∧ i ≤ n ∧ i < 12 := ⟨valid.1, valid.2, by omega⟩
        rw [if_pos active]
        refine ⟨t, q, ?_, ⟨read_put _ _ _, lt, kt, en.linkAligned, en.space, rfl, rfl⟩,
          rfl, rfl, rfl, ?_, memU⟩
        · unfold entryTrace
          rw [if_neg high, if_neg past, if_neg fullAppend]
          exact prefixRun (trace_cons 6 _ (by decide) r₄ (read_put _ _ _) rfl
            (trace_cons 10 _ (by decide) r₅ (read_put _ _ _) rfl
              (trace_cons 14 _ (by decide) r₆ (read_put _ _ _) rfl
                (trace_append run (trace_cons 24 (event c 24 (some (.read c.pnPtr))) (by decide) rv pcU (by simp [observe,pnU])
                  (trace_cons 26 _ (by decide) rw₁ (read_put _ _ _) rfl
                    (trace_cons 30 _ (by decide) rt (read_put _ _ _) rfl (.nil _))))))))
        · simp [t,w,v,advance,put,Std.ExtDHashMap.get?_insert]

end Quic.RangeInsert.RISCV64
