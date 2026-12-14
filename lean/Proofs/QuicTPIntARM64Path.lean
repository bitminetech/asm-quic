import Expected.QuicTPIntARM64Path
import Proofs.QuicTPIntARM64Bounds

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option linter.unusedSimpArgs false

private abbrev Until (ret : Word) := Prefix advance (fun u => u.pc = ret)
private def Clear (ret : Word) (es : List Observation) := ∀ e ∈ es, e.pc ≠ ret
variable {base ret : Word}

private theorem outside {b r : Word} {k : Nat} (out : k ≤ (r-b).toNat)
    (n : Word) (short : n.toNat < k) : b+n ≠ r := by
  intro eq
  subst r
  rw [BitVec.add_comm b, BitVec.add_sub_cancel] at out
  omega

private theorem notSite (out : Away base ret) {i : Nat} (h : i < 100) : addr base i ≠ ret := by
  apply outside out.1
  rw [BitVec.toNat_ofNat]
  omega

private theorem fetchPlain (p : Word) (ws : List (BitVec 32)) (s : State) :
    (Program.ofWords p ws [] noSyscalls).fetchMem s.mem s.pc = (Program.ofWords 0 [] [] noSyscalls).fetchMem s.mem s.pc := by
  simp [Program.ofWords, Program.fetchMem, Program.externAt?, Program.hookAtOff?]

private theorem wrapPath (run : Fetched base s es t) (away : Clear ret es) : Until ret s t := by
  induction run with
  | done => exact .done _
  | @next u v i trace live fetch _ ih =>
    have head := away _ List.mem_cons_self
    have pc : (observe u i).pc = u.pc := by unfold observe; dsimp; split <;> rfl
    rw [pc] at head
    refine .next head ?_ (ih (fun _ h => away _ (List.mem_cons_of_mem _ h)))
    unfold program at fetch
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch]
    rfl

section
open Quic.Vlen.ARM64 in
private theorem VlenPath {n : Nat} {b : Word} {s t : State} {es : List Quic.Vlen.ARM64.Observation}
    (run : Quic.Vlen.ARM64.run (Quic.Vlen.ARM64.program b) n s = some (t,es))
    (clear : Quic.Vlen.ARM64.Observation.fetch ret ∉ es) : Until ret s t := by
  induction n generalizing s es with
  | zero =>
    have eq : s = t := congrArg Prod.fst (Option.some.inj run)
    subst t
    exact .done _
  | succ n ih =>
    simp only [Quic.Vlen.ARM64.run] at run
    split at run
    · cases fetch : (Quic.Vlen.ARM64.program b).fetchMem s.mem s.pc with
      | none => simp [fetch] at run
      | some i =>
        cases step : Quic.Vlen.ARM64.run (Quic.Vlen.ARM64.program b) n
            ((Quic.Vlen.ARM64.program b).evalInst i s) with
        | none => simp [fetch,step] at run
        | some pair =>
          obtain ⟨last, rest⟩ := pair
          simp [fetch,step] at run
          obtain ⟨rfl,rfl⟩ := run
          have head : s.pc ≠ ret := fun eq => clear (List.mem_append_left _
            (by rw [← eq]; exact List.mem_cons_self))
          refine .next head ?_ (ih step (fun h => clear (List.mem_append_right _ h)))
          change (Program.ofWords b Quic.Vlen.ARM64.words [] noSyscalls).fetchMem s.mem s.pc = some i at fetch
          rw [fetchPlain] at fetch
          unfold advance
          rw [fetch]
          rfl
    · contradiction
end

section
open Quic.Vput.ARM64 in
private theorem VputPath {n : Nat} {b : Word} {s t : State} {es : List Quic.Vput.ARM64.Observation}
    (run : Quic.Vput.ARM64.run (Quic.Vput.ARM64.program b) n s = some (t,es))
    (clear : Quic.Vput.ARM64.Observation.fetch ret ∉ es) : Until ret s t := by
  induction n generalizing s es with
  | zero =>
    have eq : s = t := congrArg Prod.fst (Option.some.inj run)
    subst t
    exact .done _
  | succ n ih =>
    simp only [Quic.Vput.ARM64.run] at run
    split at run
    · cases fetch : (Quic.Vput.ARM64.program b).fetchMem s.mem s.pc with
      | none => simp [fetch] at run
      | some i =>
        cases step : Quic.Vput.ARM64.run (Quic.Vput.ARM64.program b) n
            ((Quic.Vput.ARM64.program b).evalInst i s) with
        | none => simp [fetch,step] at run
        | some pair =>
          obtain ⟨last, rest⟩ := pair
          simp [fetch,step] at run
          obtain ⟨rfl,rfl⟩ := run
          have head : s.pc ≠ ret := fun eq => clear (List.mem_append_left _
            (by rw [← eq]; exact List.mem_cons_self))
          refine .next head ?_ (ih step (fun h => clear (List.mem_append_right _ h)))
          change (Program.ofWords b Quic.Vput.ARM64.words [] noSyscalls).fetchMem s.mem s.pc = some i at fetch
          rw [fetchPlain] at fetch
          unfold advance
          rw [fetch]
          rfl
    · contradiction
end

private theorem widthPath (away : Away base ret) (e : Quic.Vlen.ARM64.Entry (widthBase base) s)
    (ran : Quic.Vlen.ARM64.final (widthBase base) s = some (t,tr)) : Until ret s t := by
  obtain ⟨u,exe,_⟩ := Quic.Vlen.ARM64.execution _ _ e
  apply VlenPath ran
  have eq := congrArg Prod.snd (Option.some.inj (ran.symm.trans exe))
  dsimp only at eq
  rw [eq]
  have ne (i : Word) (h : i.toNat < 76) := (outside away.2.1 i h).symm
  have nz : ret ≠ widthBase base := by simpa using ne 0 (by decide)
  unfold Quic.Vlen.ARM64.expectedTrace
  try dsimp only
  (repeat' split) <;> simp (disch := decide) [ne, nz]

private theorem putPath (away : Away base ret) (e : Quic.Vput.ARM64.Entry (writerBase base) s)
    (ran : Quic.Vput.ARM64.final (writerBase base) s = some (t,tr)) : Until ret s t := by
  obtain ⟨u,exe,_⟩ := Quic.Vput.ARM64.expectedRun _ _ e
  apply VputPath ran
  have eq := congrArg Prod.snd (Option.some.inj (ran.symm.trans exe))
  dsimp only at eq
  rw [eq]
  have ne (i : Word) (h : i.toNat < 128) := (outside away.2.2 i h).symm
  have nz : ret ≠ writerBase base := by simpa using ne 0 (by decide)
  have tail (n : Nat) : Quic.Vput.ARM64.Observation.fetch ret ∉
      Quic.Vput.ARM64.encodeTrace (writerBase base) (Quic.Vput.ARM64.output s) (s.readReg64 .lr) n := by
    induction n with
    | zero => simp (disch := decide) [Quic.Vput.ARM64.encodeTrace, ne]
    | succ n ih => simp (disch := decide) [Quic.Vput.ARM64.encodeTrace, Quic.Vput.ARM64.batchTrace, ne, ih]
  unfold Quic.Vput.ARM64.prelude Quic.Vput.ARM64.postTrace
  try dsimp only
  (repeat' split) <;> simp (disch := decide) [Quic.Vput.ARM64.capacityTrace, Quic.Vput.ARM64.launchTrace, tail, ne, nz]

private theorem appendClear {xs ys} : Clear ret (xs ++ ys) ↔ Clear ret xs ∧ Clear ret ys := by
  constructor
  · exact fun h => ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · exact fun ⟨a,b⟩ e m => (List.mem_append.mp m).elim (a e) (b e)

private theorem consClear : Clear ret (x :: xs) ↔ x.pc ≠ ret ∧ Clear ret xs := by simp [Clear]
private theorem nilClear : Clear ret [] := by simp [Clear]

private theorem copyClear (away : Away base ret) (stage : Fin 3) (a b : Word) (n : Nat) :
    Clear ret (copyEvents base stage a b n) := by
  induction n generalizing a b with
  | zero => exact nilClear
  | succ n ih =>
    simp (disch := omega) only [copyEvents, appendClear, consClear, nilClear, copyHead, writerSetup,
      notSite away, ih, true_and, and_true, ne_eq, not_false_eq_true]

private theorem publishClear (away : Away base ret) (src dst : Word) (wide : Bool) (n : Nat) :
    Clear ret (publicationEvents base src dst wide n) := by
  rw [publicationEvents]
  by_cases step : publishWidth wide ≤ n
  · rw [if_pos step, appendClear]
    refine ⟨?_, publishClear away _ _ _ _⟩
    cases wide <;> simp (disch := decide) only [if_true, Bool.false_eq_true, if_false, consClear, nilClear,
      publishSite, notSite away, true_and, and_true, ne_eq, not_false_eq_true]
  · rw [if_neg step]
    cases wide
    · simp (disch := decide) only [Bool.false_eq_true, if_false, consClear, nilClear, publishSite,
        notSite away, true_and, and_true, ne_eq, not_false_eq_true]
    · rw [if_pos rfl, appendClear]
      refine ⟨?_, publishClear away _ _ _ _⟩
      simp (disch := decide) only [consClear, nilClear, publishSite, notSite away, true_and,
        and_true, ne_eq, not_false_eq_true]
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

private theorem stagePath (away : Away base ret) {stage : Fin 3} (ran : StagedCall base stage s t w) :
    Until ret s t := by
  obtain ⟨a,b,tr,pro,writer,copy,entry,_⟩ := ran
  refine (wrapPath pro ?_).trans ((putPath away entry writer).trans (wrapPath copy ?_))
  · simp (disch := omega) only [writerTrace, writerSetup, consClear, nilClear, notSite away,
      true_and, and_true, ne_eq, not_false_eq_true]
  · refine appendClear.mpr ⟨?_,copyClear away _ _ _ _⟩
    simp (disch := omega) only [copySetupTrace, writerSetup, consClear, nilClear, notSite away,
      true_and, and_true, ne_eq, not_false_eq_true]

theorem firstReturn {s v u a b c d f g h t : State} {e : CallEntry base s}
    (away : Away base (ptr s 30)) (run : CallExecution base s e v u a b c d f g h t wt ft) :
    Returned s t := by
  obtain ⟨pro,width,z,id,one,len,two,val,three,finish,pc,_,_,_,out,_,entry,_⟩ := run
  refine ⟨(wrapPath pro ?_).trans ((widthPath away entry width).trans
    ((wrapPath z ?_).trans ((stagePath away id).trans
    ((wrapPath one ?_).trans ((stagePath away len).trans
    ((wrapPath two ?_).trans ((stagePath away val).trans
    ((wrapPath three ?_).trans (wrapPath finish ?_))))))))), pc⟩
  all_goals try solve
    | simp (disch := decide) only [prefixTrace, bridgeTrace, consClear, nilClear, notSite away,
        true_and, and_true, ne_eq, not_false_eq_true]
  split at out <;> rw [out.1] <;>
    simp (disch := decide) only [capacityTrace, restoreTrace, publishSetupTrace, appendClear, consClear,
      nilClear, publishClear away, notSite away, true_and, and_true, ne_eq, not_false_eq_true]

end Quic.TPInt.ARM64
