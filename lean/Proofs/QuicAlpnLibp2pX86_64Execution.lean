import Proofs.QuicAlpnLibp2pX86_64Safety

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.AlpnLibp2p.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) (hi : i < 50) :
    Frame s (scalar base s i) := by
  have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Frame, scalar, logicState, shiftState, Cpu.undefBit, Oracle.draw,
      Flags.sub, Flags.add, Flags.fromResult, Flags.logic, Flags.inc, Flags.dec,
      Regs.set]
    all_goals try (refine ⟨?_, ?_⟩ <;> first | rfl | skip)
    all_goals try (split <;> simp)
    all_goals try
      intro r a b c d e f
      cases r <;> simp_all [Regs.get]

theorem frameTrans {s t u : Cpu} (a : Frame s t) (b : Frame t u) : Frame s u := by
  refine ⟨fun r a1 a2 a3 a4 a5 a6 => (b.1 r a1 a2 a3 a4 a5 a6).trans (a.1 r a1 a2 a3 a4 a5 a6),
    b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, ?_⟩
  have h := congrArg (fun u : Cpu =>
    {u with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) b.2.2.2
  exact h.trans a.2.2.2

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

theorem scalarMem (base : Address) (s : Cpu) (i : Nat) (hi : i < 50) :
    (scalar base s i).mem = if i = 47 then s.mem.writeSize .q s.regs.rdx s.regs.rax else s.mem := by
  have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [scalar, logicState, shiftState, Cpu.undefBit, Oracle.draw]
  all_goals split <;> rfl

theorem scalarStack (base : Address) (s : Cpu) (i : Nat) (hi : i < 50) :
    (scalar base s i).regs.rsp = if i = 49 then s.regs.rsp + 8 else s.regs.rsp := by
  have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [scalar, logicState, shiftState, Cpu.undefBit, Oracle.draw, Regs.set]
  all_goals split <;> rfl

private theorem storeTarget (p : Public) (s : Cpu) (e : Access)
    (obs : observe (opAt 47) s = e) (safe : AllowsWrite p e.write) : s.regs.rdx = p.output := by
  rw [← obs] at safe
  change Inside (region p.output 8) _ 8 at safe
  simp [opAt, encodings, Ea.addr, Ea.offset, Regs.get, Inside, region] at safe
  exact BitVec.eq_of_toNat_eq (by omega)

private theorem preserveImage (os : OS) (p : Public) (s : Cpu) (i : Nat) (hi : i < 50)
    (img : HasImage p.entry s.mem) (geom : EntryGeometry os.profile p)
    (obs : observe (opAt i) s = e) (safe : AllowsWrite p e.write) :
    HasImage p.entry (scalar p.entry s i).mem := by
  rw [scalarMem _ _ _ hi]
  by_cases st : i = 47
  · subst i
    simp only [if_pos rfl]
    rw [storeTarget p s e obs safe]
    intro j hj
    rw [← img j hj]
    have size : image.length = imageExtent os.profile := by cases os <;> decide
    change (s.mem.writeN p.output s.regs.rax 8).read (address p.entry j) = _
    apply writeN_other
    intro k hk eq
    have text := addressInside _ _ _ geom.codeValid (show j < imageExtent os.profile from size ▸ hj)
    have out := addressInside _ _ _ geom.outputValid hk
    exact geom.separatedImage _ (eq ▸ out) text
  · simpa [st] using img

private theorem preserveReturn (os : OS) (p : Public) (s : Cpu) (i : Nat) (hi : i < 50)
    (word : s.mem.readSize .q p.stack = p.returnPC) (geom : EntryGeometry os.profile p)
    (obs : observe (opAt i) s = e) (safe : AllowsWrite p e.write) :
    (scalar p.entry s i).mem.readSize .q p.stack = p.returnPC := by
  rw [scalarMem _ _ _ hi]
  by_cases st : i = 47
  · subst i
    simp only [if_pos rfl]
    rw [storeTarget p s e obs safe, ← word]
    change (s.mem.writeN p.output s.regs.rax 8).readN p.stack 8 = _
    apply readN_eq
    intro j hj
    apply writeN_other
    intro k hk eq
    have stk := addressInside _ _ _ geom.stackValid (show j < os.profile.stack from by rw [stackSize os]; exact hj)
    have out := addressInside _ _ _ geom.outputValid hk
    exact geom.separatedStack _ (eq ▸ out) stk
  · simpa [st] using word

theorem executePlan (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (rows : List Row) (indices : Indices rows) (s t : Cpu) (run : plan p.entry rows s t)
    (live : s.ms = none) (image : HasImage p.entry s.mem)
    (code : CanonicalSites p.entry) (canonicalRet : canonical p.returnPC = true)
    (stack : s.regs.rsp = p.stack) (word : s.mem.readSize .q p.stack = p.returnPC)
    (outside : ¬ (region p.entry (imageExtent os.profile)).Contains p.returnPC)
    (safe : ∀ e ∈ rows.map Prod.snd, Safe os p e) :
    Executes p.entry (rows.map Prod.snd) s t ∧
      t.regs.rsp = (if (rows.map Prod.fst).contains 49 then p.stack + 8 else p.stack) := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := run
    subst t
    exact ⟨.stop _, stack⟩
  | cons row rest ih =>
    rcases row with ⟨i, e⟩
    obtain ⟨pc, obs, next⟩ := run
    have ix : i < 50 := indices _ List.mem_cons_self
    have hsafe := safe e (by simp)
    have eval := evalScalar p.entry s ⟨i, ix⟩ live pc code (by intro _; rw [stack, word]; exact canonicalRet)
    have loaded := fetchAt p.entry s ⟨i, ix⟩ image pc
    let u := scalar p.entry s i
    change plan p.entry rest u t at next
    by_cases last : i = 49
    · subst i
      have atRet : u.rip = p.returnPC := by simpa [u, scalar, stack] using word
      have noMore : rest = [] := by
        cases rest with
        | nil => rfl
        | cons nxt rest =>
          rcases nxt with ⟨j, ey⟩
          obtain ⟨jpc, jObs, _⟩ := next
          have yup := safe ey (by simp)
          have same : ey.pc = u.rip := by
            rw [← jObs]
            unfold observe
            split <;> rfl
          have hf := yup.2.1
          rw [same, atRet] at hf
          exfalso
          apply outside
          exact ⟨hf.1, by have := yup.1; have upper := hf.2; change p.returnPC.toNat + ey.fetch ≤ _ at upper; omega⟩
      subst rest
      have eq : u = t := next
      subst t
      rw [← obs]
      simp only [List.map_cons, List.map_nil]
      refine ⟨.next live loaded (eval.symm ▸ .stop _), ?_⟩
      simpa [stack] using scalarStack p.entry s 49 (by decide)
    · have stay : u.regs.rsp = p.stack := by simpa [last, stack] using scalarStack p.entry s i ix
      have wnext := preserveReturn os p s i ix word g obs hsafe.2.2.2.1
      have inext := preserveImage os p s i ix image g obs hsafe.2.2.2.1
      have lnext : u.ms = none := (congrArg Cpu.ms (scalarFrame p.entry s i ix).2.2.2).trans live
      obtain ⟨path, stackOut⟩ := ih (fun r hr => indices _ (List.mem_cons_of_mem _ hr)) u next lnext
        inext stay wnext (fun e he => safe e (by simp [he]))
      refine ⟨?_, ?_⟩
      · rw [← obs]
        exact .next live loaded (eval.symm ▸ path)
      · change t.regs.rsp = (if (i :: rest.map Prod.fst).contains 49 then p.stack + 8 else p.stack)
        rw [List.contains_cons]
        have neq : (49 == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm last)
        rw [neq, Bool.false_or]
        exact stackOut

end Quic.AlpnLibp2p.X86_64
