import Proofs.QuicSigalgsOkX86_64Safety

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.SigalgsOk.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)


theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) (hi : i < 29) :
    Frame s (scalar base s i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [scalar]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r a b c d e f
      cases r <;> simp_all [atPC, write, cmp, logical, branch, shiftLength, subtract,
        publish, returned, Regs.get, Regs.set, Cpu.undefBit]
    all_goals
      simp [atPC, write, cmp, logical, branch, shiftLength, subtract, publish, returned,
        Cpu.undefBit] <;> try rfl

private theorem scalarStackMem (base : Address) (s : Cpu) (i : Nat) (hi : i < 29) :
    (scalar base s i).regs.rsp = (if i = 28 then s.regs.rsp + 8 else s.regs.rsp) ∧
    (scalar base s i).mem =
      (if i = 26 then s.mem.writeSize .q s.regs.rdx s.regs.rax else s.mem) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [scalar, publish, address] <;> exact ⟨rfl, rfl⟩

theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d e f => (tu.1 r a b c d e f).trans (st.1 r a b c d e f),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

theorem planFrame (base : Address) (rows : List Row) (s t : Cpu)
    (valid : Indices rows) (run : plan base rows s t) : Frame s t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := run
    subst t
    exact ⟨fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
  | cons row rest ih =>
    rcases row with ⟨i, e⟩
    exact frameTrans (scalarFrame base s i (valid _ List.mem_cons_self))
      (ih _ (fun r hr => valid r (List.mem_cons_of_mem _ hr)) run.2.2)

private theorem storeAddress (p : Public) (s : Cpu) (e : Access)
    (obs : (((encodings[26]?).map Prod.snd).map (fun i => observe i s)) = some e)
    (allowed : AllowsWrite p e.write) : s.regs.rdx = p.output := by
  have hw : e.write = some (s.regs.rdx, 8) := by
    simp [encodings, observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at obs
    rw [← obs]
  rw [hw] at allowed
  change p.output.toNat ≤ s.regs.rdx.toNat ∧
    s.regs.rdx.toNat + 8 ≤ p.output.toNat + 8 at allowed
  apply BitVec.eq_of_toNat_eq
  omega

theorem observePC (op : Instr) (s : Cpu) : (observe op s).pc = s.rip := by
  unfold observe
  split <;> rfl

private theorem retNoRows (p : Public) (s t : Cpu) (tail : List Row)
    (run : plan p.entry tail (scalar p.entry s 28) t)
    (ret : s.mem.readSize .q s.regs.rsp = p.returnPC)
    (outside : ∀ e ∈ tail.map Prod.snd, e.pc ≠ p.returnPC)
    (valid : Indices tail) : tail = [] := by
  cases tail with
  | nil => rfl
  | cons row more =>
    rcases row with ⟨i, e⟩
    have obs := run.2.1
    have bound : i < encodings.length := valid _ List.mem_cons_self
    rw [List.getElem?_eq_getElem bound, Option.map_some, Option.map_some, Option.some.injEq] at obs
    have h := outside e List.mem_cons_self
    apply False.elim
    apply h
    rw [← obs]
    exact (observePC _ _).trans ret

theorem executePlan (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (rows : List Row) (valid : Indices rows) (s t : Cpu)
    (run : plan p.entry rows s t) (live : s.ms = none) (img : HasImage p.entry s.mem)
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (sp : s.regs.rsp = p.stack) (ret : s.mem.readSize .q p.stack = p.returnPC)
    (canonicalRet : canonical p.returnPC = true)
    (outside : ∀ e ∈ rows.map Prod.snd, e.pc ≠ p.returnPC)
    (safe : ∀ e ∈ rows.map Prod.snd, Safe os p e) : Executes p.entry (rows.map Prod.snd) s t := by
  induction rows generalizing s with
  | nil =>
    have h : s = t := run
    subst t
    exact .stop _
  | cons row tail ih =>
    obtain ⟨i, e⟩ := row
    obtain ⟨pc, obs, more⟩ := run
    have bound : i < encodings.length := valid _ List.mem_cons_self
    let idx : Fin encodings.length := ⟨i, bound⟩
    have pc' : s.rip = address p.entry (offset idx) := by
      simpa [offset, idx, List.getElem?_eq_getElem (show i < offsets.length from bound)] using pc
    have stepEq := scalar_step p.entry s idx pc' live code (by rw [sp, ret]; exact canonicalRet)
    have fetchEq := fetchImage p.entry s idx img pc'
    have observation := obs
    rw [List.getElem?_eq_getElem bound, Option.map_some, Option.map_some, Option.some.injEq] at observation
    simp only [List.map_cons, Prod.snd]
    rw [← observation]
    refine .next live fetchEq ?_
    change Executes p.entry (tail.map Prod.snd) (step (inst idx) s) t
    rw [stepEq]
    have validTail : Indices tail := fun r h => valid r (List.mem_cons_of_mem _ h)
    have outsideTail : ∀ e ∈ tail.map Prod.snd, e.pc ≠ p.returnPC :=
      fun ev hev => outside ev (List.mem_cons_of_mem _ hev)
    by_cases isRet : i = 28
    · subst i
      have empty := retNoRows p s t tail more (sp ▸ ret) outsideTail validTail
      subst tail
      have eq : scalar p.entry s 28 = t := more
      rw [eq]
      exact .stop _
    · have fact := scalarStackMem p.entry s i bound
      have stackNext : (scalar p.entry s i).regs.rsp = p.stack := by
        rw [fact.1, if_neg isRet, sp]
      have liveNext : (scalar p.entry s i).ms = none :=
        (congrArg Cpu.ms (scalarFrame p.entry s i bound).2.2.2).trans live
      apply ih validTail _ more liveNext _ stackNext _ outsideTail
        (fun ev hev => safe ev (List.mem_cons_of_mem _ hev))
      · intro j hj
        rw [fact.2]
        by_cases storeStep : i = 26
        · subst i
          have output := storeAddress p s e obs (safe e List.mem_cons_self).2.2.2.1
          rw [if_pos rfl, output]
          change (s.mem.writeN p.output s.regs.rax 8).read (address p.entry j) = _
          rw [memoryOther, img j hj]
          intro k hk clash
          have size : imageExtent os.profile = 90 := by cases os <;> rfl
          have vc := g.codeValid
          rw [size] at vc
          have pos := addressInside p.entry 90 j vc hj
          rw [← size, clash] at pos
          exact g.separatedImage _ (addressInside _ _ _ g.outputValid hk) pos
        · rw [if_neg storeStep]
          exact img j hj
      · rw [fact.2]
        by_cases storeStep : i = 26
        · subst i
          have output := storeAddress p s e obs (safe e List.mem_cons_self).2.2.2.1
          rw [if_pos rfl, output, wordOther, ret]
          intro j hj k hk clash
          have size : os.profile.stack = 8 := by cases os <;> rfl
          have vs := g.stackValid
          rw [size] at vs
          have pos := addressInside p.stack 8 j vs hj
          rw [← size, clash] at pos
          exact g.separatedStack _ (addressInside _ _ _ g.outputValid hk) pos
        · rwa [if_neg storeStep]

end Quic.SigalgsOk.X86_64
