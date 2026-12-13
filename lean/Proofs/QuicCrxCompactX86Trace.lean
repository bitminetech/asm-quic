import Proofs.QuicCrxCompactX86Run

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem returnTraceSafe {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (path : ReturnPath)
    (o : Observation) (mem : o ∈ returnTrace l.actualEntry (key l s).stack path) :
    Safe os.profile (linkedImage os.profile) s.cpu.mem.read (key l s) o := by
  let k := key l s
  have geo : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  let r := stackLoan os.profile k
  have size : r.size = 8 := by cases os <;> rfl
  have permit : FitsLive r ⟨.read, k.stack, 8⟩ := by
    simpa only [offsetZero] using
      offsetFits r (geo.readValid r (by simp [r, reads])) 0 8 (by rw [size]; decide) (by decide) .read
  have ret (i : Nat) (bound : i+1 ≤ 333) :
      Safe os.profile (linkedImage os.profile) s.cpu.mem.read k (readAt l.actualEntry i 1 k.stack 8) := by
    refine ⟨rfl, bodyCodeFits entry i 1 bound (by decide), ?_⟩
    intro e he
    simp only [readAt, List.mem_singleton] at he
    subst e
    exact .inr (.inr (.inr permit))
  cases path
  all_goals
    have h := List.mem_cons.mp mem
    rcases h with rfl | mem
    · apply And.left (idleBody entry _ _ (by decide) (by decide))
    · have eq := List.mem_singleton.mp mem
      subst o
      exact ret _ (by decide)

theorem checkedTraceSafe {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (small : inputCount s ≤ 4) (o : Observation)
    (mem : o ∈ checkedTrace l s) :
    Safe os.profile (linkedImage os.profile) s.cpu.mem.read (key l s) o := by
  unfold checkedTrace at mem
  dsimp only at mem
  rcases List.mem_append.mp mem with prior | ret
  · rcases List.mem_append.mp prior with val | cop
    · exact (validationBody entry small o val).1
    · by_cases go : validationSite (inputState s) = 175
      · rw [if_pos go] at cop
        have writing := compactSite s go
        obtain ⟨cnt, _, room, _⟩ := compactParams small writing
        exact (compactBody entry writing small _ (by omega) (copyLen s) (movedExact writing) room o cop).1
      · simp [go] at cop
  · exact returnTraceSafe entry _ o ret

private theorem scanPlanLen (base : Word) (m : Bytes) (n : Nat) (p stop : Word) :
    (scanPlan base m n p stop).trace.length ≤ 2 + 9*n := by
  induction n generalizing p stop with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold scanPlan
    dsimp only
    simp only [scanLoopTrace, scanNextTrace]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil]
    · rename_i happy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at happy
      have b := ih (offset p 16) (word m (offset (offset p 16) 8))
      simp [happy.1, happy.2] at *
      omega
    · split <;> (try split) <;> simp <;> omega

private theorem validationBound {os : OS} {l : Load os.profile} {s : State}
    (small : inputCount s ≤ 4) : (validationTrace l s).length ≤ 60 := by
  have scan : (scanTrace l.actualEntry (key l s).space (inputTaken s) s.cpu.mem.read (inputCount s)).length ≤ 44 := by
    unfold scanTrace
    dsimp only
    rw [List.length_append]
    have lm := scanPlanLen l.actualEntry s.cpu.mem.read (inputCount s-1) (slotAt (key l s).space 0)
      (word s.cpu.mem.read (offset (slotAt (key l s).space 0) 8))
    simp only [scanStartTrace, rangeHeadTrace, firstGuardTrace]
    (repeat' split) <;> simp only [List.length_append, List.length_cons, List.length_nil] at * <;> omega
  have tail (base org take stop : Word) : (tailTrace base org take stop).length ≤ 11 := by
    unfold tailTrace absoluteTrace
    (repeat' split) <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  unfold validationTrace
  dsimp only
  rw [show (key l s).entry = l.actualEntry from rfl]
  simp only [headTrace, List.length_append, List.length_cons, List.length_nil]
  split
  · simp only [List.length_nil]
    omega
  · have h := tail l.actualEntry (inputOrigin s) (inputTaken s) ‹Word›
    omega

private theorem rewriteBound (base space take : Word) (n : Nat) (m : Bytes) :
    (rewriteTrace base space take n m).length ≤ 13+15*n := by
  have sh (i n : Nat) : (shiftRestTrace base space n i).length = 6*n+2 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [shiftRestTrace, shiftNextTrace, shiftDecTrace, ih]; omega
  have slide (i n : Nat) : (slideRestTrace base space n i).length = 9*n+2 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [slideRestTrace, slideStepTrace, slideTestTrace, ih]; omega
  unfold rewriteTrace
  simp only [shiftHeadTrace, retireTestTrace, retireCountTrace, List.length_append, List.length_cons, List.length_nil]
  split <;> simp [sh, slide] <;> omega

theorem checkedTraceBound {os : OS} {l : Load os.profile} {s : State}
    (small : inputCount s ≤ 4) :
    (checkedTrace l s).length ≤ 128 + 7*moved s.cpu.mem.read (key l s) := by
  have pre := validationBound (l := l) small
  have finish : (returnTrace l.actualEntry (key l s).stack (returnPath s)).length = 2 := rfl
  unfold checkedTrace
  dsimp only
  rw [show (key l s).entry = l.actualEntry from rfl]
  simp only [List.length_append, finish]
  split
  · rename_i go
    have writing := compactSite s go
    have move : moved s.cpu.mem.read (key l s) = copyLen s := movedExact writing
    rw [move]
    unfold compactTrace
    rw [show (key l s).entry = l.actualEntry from rfl]
    simp only [List.length_append, publishTrace, prepTrace, List.length_cons, List.length_nil, copyTraceLength]
    have h := rewriteBound l.actualEntry (key l s).space (inputTaken s) (inputCount s-1)
      (compactIntermediate (key l s) s.cpu.mem.read (inputOrigin s) (inputTaken s) (copyLen s))
    omega
  · simp only [List.length_nil]
    omega

end Quic.CrxCompact.X86_64
