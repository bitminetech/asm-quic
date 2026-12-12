import Proofs.QuicLowSARM64Memory

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)
open EthLib.Base.ByteOrder

theorem Plan.append {p : Public} {xs ys : List Nat} {s t u : State}
    (first : Plan p xs s t) (second : Plan p ys t u) :
    Plan p (xs ++ ys) s u := by
  induction xs generalizing s with
  | nil =>
    change s = t at first
    simpa [first] using second
  | cons i xs ih =>
    obtain ⟨valid, pc, allowed, ptr, tail⟩ := first
    exact ⟨valid, pc, allowed, ptr, ih tail⟩

theorem Plan.link {p : Public} {xs : List Nat} {s t : State} (plan : Plan p xs s t) :
    r64 t .lr = r64 s .lr := by
  induction xs generalizing s with
  | nil => simpa [Plan] using congrArg (fun st => r64 st .lr) (show s = t from plan).symm
  | cons i xs ih =>
    obtain ⟨bound, _, _, _, tail⟩ := plan
    have same := (scalarFrame p.entry s i bound).1 30#5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact (ih tail).trans same

def routeRows (v : Limbs) : List Nat :=
  readPrefix ++
  if v.zero then finishRows false
  else compareRows v ++
    if v.le half then finishRows true
    else
      let result := order.subtract v
      subtractionRows result.1 ++
      if result.1 || result.2.zero then finishRows false
      else commitRows ++ finishRows true

private theorem comparisonBound (v : Limbs) : (compareRows v).length ≤ 24 := by
  unfold compareRows compareBranches
  repeat first | split | decide +revert

theorem routeBound (v : Limbs) : (routeRows v).length ≤ words.length := by
  have h := comparisonBound v
  have hs (b : Bool) : (subtractionRows b).length ≤ 19 := by cases b <;> decide
  unfold routeRows
  split
  · decide +revert
  · rw [List.length_append, List.length_append]
    split
    · change 10 + ((compareRows v).length + 2) ≤ 63
      omega
    · have q := hs (order.subtract v).1
      rw [List.length_append]
      change 10 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length +
        (if (order.subtract v).1 || (order.subtract v).2.zero then finishRows false
        else commitRows ++ finishRows true).length)) ≤ 63
      split
      · change 10 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length + 2)) ≤ 63
        omega
      · change 10 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length + 8)) ≤ 63
        omega

structure Planned (p : Public) (s : State) (v : Limbs) where
  final : State
  plan : Plan p (routeRows v) s final
  returned : final.pc = p.returnPC
  status : r64 final .x0 = (if (limbResult v).isSome then 0 else 2)
  bytes : snapshot final.mem.read8 p.buffer =
    match limbResult v with
    | none => p.bytes
    | some chosen => toBE 32 chosen.value
  rollback : (limbResult v) = none → final.mem = s.mem

private theorem planCall (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    Nonempty (Planned (key (os := os) l s) s (readLimbs s.mem (input s))) := by
  let p := key (os := os) l s
  let v := readLimbs s.mem p.buffer
  change Nonempty (Planned p s v)
  have asEntry : s.pc = p.entry := h.pc
  have ptr : r64 s .x0 = p.buffer := rfl
  have ret : r64 s .lr = p.returnPC := h.link
  have sameEncoding : toBE 32 v.value = p.bytes := by
    rw [readLimbsValue, encode_decode]
    rfl
  let a := along p.entry s readPrefix
  obtain ⟨pref, apc, limbs, aptr, amem⟩ := prefixPlan p s asEntry ptr h.readable
  change Plan p readPrefix s a at pref
  change a.pc = site p.entry (if v.zero then 61 else 10) at apc
  change registerLimbs a = v at limbs
  have aRet : r64 a .lr = p.returnPC := pref.link.trans ret
  by_cases zero : v.zero = true
  · simp only [zero, ↓reduceIte] at apc
    obtain ⟨finish, target, status, mem⟩ := finishPlan p a false apc aRet
    have correct : limbResult v = none := by simp [limbResult, zero]
    refine ⟨⟨_, ?_, target, ?_, ?_, ?_⟩⟩
    · simpa [routeRows, zero] using pref.append finish
    · simp [correct, status]
    · rw [correct, mem, amem]
      try rfl
    · intro _
      exact mem.trans amem
  · simp only [zero, ↓reduceIte] at apc
    let b := along p.entry a (compareRows v)
    obtain ⟨comparison, bpc, blimbs, bptr, bmem⟩ := comparePlan p a apc
    rw [limbs] at comparison bpc blimbs bptr bmem
    change Plan p (compareRows v) a b at comparison
    have two := pref.append comparison
    have bRet : r64 b .lr = p.returnPC := two.link.trans ret
    by_cases low : v.le half = true
    · simp only [low, ↓reduceIte] at bpc
      obtain ⟨finish, target, status, mem⟩ := finishPlan p b true bpc bRet
      have correct : limbResult v = some v := by simp [limbResult, zero, low]
      refine ⟨⟨_, ?_, target, ?_, ?_, ?_⟩⟩
      · simpa [routeRows, zero, low, List.append_assoc] using two.append finish
      · simp [correct, status]
      · rw [correct, mem, bmem, amem]
        exact sameEncoding.symm
      · simp [correct]
    · simp only [low, ↓reduceIte] at bpc
      let result := order.subtract v
      let c := along p.entry b (subtractionRows result.1)
      obtain ⟨sub, cpc, climbs, cptr, cmem⟩ := subtractionPlan p b bpc
      rw [blimbs] at sub cpc climbs cptr cmem
      change Plan p (subtractionRows result.1) b c at sub
      change c.pc = site p.entry (if result.1 || result.2.zero then 61 else 53) at cpc
      have three := two.append sub
      have cRet : r64 c .lr = p.returnPC := three.link.trans ret
      by_cases invalid : (result.1 || result.2.zero) = true
      · simp only [invalid, ↓reduceIte] at cpc
        obtain ⟨finish, target, status, mem⟩ := finishPlan p c false cpc cRet
        have correct : limbResult v = none := by
          simp [limbResult, zero, low, result, invalid]
        refine ⟨⟨_, ?_, target, ?_, ?_, ?_⟩⟩
        · have invalid' : ((order.subtract v).1 || (order.subtract v).2.zero) = true := invalid
          simpa only [routeRows, if_neg zero, if_neg low, if_pos invalid', List.append_assoc] using
            three.append finish
        · simp [correct, status]
        · rw [correct, mem, cmem, bmem, amem]
          try rfl
        · intro _
          exact mem.trans (cmem.trans (bmem.trans amem))
      · simp only [invalid, ↓reduceIte] at cpc
        have allWritten : ∀ i < 4, c.mem.canWrite (address p.buffer (8*i)) 8 = true := by
          rw [cmem, bmem, amem]
          exact h.writable
        have data : r64 c .x0 = p.buffer := cptr.trans (bptr.trans aptr)
        let d := along p.entry c commitRows
        obtain ⟨commit, dpc, dmem⟩ := commitPlan p c cpc data allWritten
        have four := three.append commit
        have dRet : r64 d .lr = p.returnPC := four.link.trans ret
        obtain ⟨finish, target, status, mem⟩ := finishPlan p d true dpc dRet
        have correct : limbResult v = some result.2 := by simp [limbResult, zero, low, result, invalid]
        refine ⟨⟨_, ?_, target, ?_, ?_, ?_⟩⟩
        · have invalid' : ¬ ((order.subtract v).1 || (order.subtract v).2.zero) = true := invalid
          simpa only [routeRows, if_neg zero, if_neg low, if_neg invalid', List.append_assoc] using
            four.append finish
        · simp [correct, status]
        · rw [correct, mem, dmem, climbs]
          exact commitBytes _ _ _
        · simp [correct]

private noncomputable def certified (os : OS) (l : Load os.profile) (s : State)
    (h : Loaded os l s) := Classical.choice (planCall os l s h)

private theorem certificateRun (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    let p := key (os := os) l s
    let v := readLimbs s.mem p.buffer
    let a := certified os l s h
    (registered os).run l s ((routeRows v).map (event p)) a.final ∧
      Frame s a.final ∧ MemFrame p s.mem a.final.mem := by
  let p := key (os := os) l s
  let a := certified os l s h
  obtain ⟨steps, frame, mem⟩ := planExec p h.geometry a.plan h.image h.live
  refine ⟨⟨steps, a.returned, ?_⟩, frame, mem⟩
  intro e present ret
  change e.pc = p.returnPC at ret
  have inside := (planFootprint p h.geometry a.plan e present).1
  rw [ret] at inside
  exact h.geometry.returnOutside inside

private theorem replay (os : OS) (l : Load os.profile) (s t : State) (trace : List Access)
    (h : Loaded os l s) (run : (registered os).run l s trace t) :
    let p := key (os := os) l s
    let v := readLimbs s.mem p.buffer
    let a := certified os l s h
    trace = (routeRows v).map (event p) ∧ t = a.final ∧
      Frame s t ∧ MemFrame p s.mem t.mem := by
  obtain ⟨tested, frame, memory⟩ := certificateRun os l s h
  obtain ⟨eqTrace, eqState⟩ :=
    uniqueReturn run.1 tested.1 run.2.1 tested.2.1 run.2.2 tested.2.2
  refine ⟨eqTrace, eqState, ?_⟩
  subst t
  exact ⟨frame, memory⟩

private theorem specEffects (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    let p := key (os := os) l s
    let a := certified os l s h
    r64 a.final .x0 = (reference p.bytes).1 ∧
    snapshot a.final.mem.read8 p.buffer = (reference p.bytes).2 ∧
    (r64 a.final .x0 ≠ 0 → a.final.mem = s.mem) := by
  let p := key (os := os) l s
  let a := certified os l s h
  let v := readLimbs s.mem p.buffer
  have scalar := readLimbsValue s.mem p.buffer
  change v.value = ofBE p.bytes.toList at scalar
  have correct := reference_bytes p.bytes
  rw [← scalar, ← limbResult_correct v] at correct
  have st := a.status
  have bytes := a.bytes
  have rollback := a.rollback
  change r64 a.final .x0 = (if (limbResult v).isSome then 0 else 2) at st
  change snapshot a.final.mem.read8 p.buffer =
    (match limbResult v with | none => p.bytes | some z => toBE 32 z.value) at bytes
  change (limbResult v) = none → a.final.mem = s.mem at rollback
  change r64 a.final .x0 = (reference p.bytes).1 ∧
    snapshot a.final.mem.read8 p.buffer = (reference p.bytes).2 ∧
    (r64 a.final .x0 ≠ 0 → a.final.mem = s.mem)
  rw [correct]
  cases e : limbResult v <;> simp [e] at st bytes rollback ⊢
  · exact ⟨st, bytes, fun _ => rollback⟩
  · exact ⟨st, bytes, by rw [st]; simp⟩

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s trace t h run
    have result := replay os l s t trace h run
    rw [result.2.1]
    exact (specEffects os l s h).1
  · intro l s trace t h run
    have result := replay os l s t trace h run
    refine ⟨?_, result.2.2.2.2.1, result.2.2.2.2.2⟩
    rw [result.2.1]
    exact (specEffects os l s h).2.1
  · intro l s trace t h run e live
    have result := replay os l s t trace h run
    rw [result.1] at live
    have fromPlan := planFootprint _ h.geometry (certified os l s h).plan e live
    exact ⟨fromPlan.1, fromPlan.2.1, fromPlan.2.2.1⟩
  · intro l s trace t h run failed
    have result := replay os l s t trace h run
    rw [result.2.1] at failed ⊢
    change (certified os l s h).final.mem.read8 = s.mem.read8
    rw [(specEffects os l s h).2.2 failed]
  · intro l s trace t h run
    have result := replay os l s t trace h run
    exact ⟨run.2.1, (congrArg State.status result.2.2.1.2).trans h.live, result.2.2.1⟩
  · constructor
    · intro l s h
      exact ⟨_, _, (certificateRun os l s h).1⟩
    · intro l s trace t h run
      rw [(replay os l s t trace h run).1, List.length_map]
      exact routeBound _
  · intro l s trace t l' s' trace' t' h h' same run run'
    let p := key (os := os) l s
    let p' := key (os := os) l' s'
    change p = p' at same
    have wordsEqual : readLimbs s.mem p.buffer = readLimbs s'.mem p'.buffer := by
      apply value_injective
      rw [readLimbsValue, readLimbsValue]
      change ofBE p.bytes.toList = ofBE p'.bytes.toList
      rw [same]
    rw [(replay os l s t trace h run).1, (replay os l' s' t' trace' h' run').1]
    change (routeRows (readLimbs s.mem p.buffer)).map (event p) =
      (routeRows (readLimbs s'.mem p'.buffer)).map (event p')
    rw [wordsEqual, same]
  · intro l s trace t h run e inTrace
    rw [(replay os l s t trace h run).1] at inTrace
    exact (planFootprint _ h.geometry (certified os l s h).plan e inTrace).2.2.2

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.LowS.ARM64
