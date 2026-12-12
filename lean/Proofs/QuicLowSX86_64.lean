import Proofs.QuicLowSX86_64Control

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64

open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)
open EthLib.Base.ByteOrder

def routeRows (v : Limbs) : List Nat :=
  readRows ++
  if v.zero then finishRows false
  else compareRows v ++
    if v.le half then finishRows true
    else
      let result := order.subtract v
      subtractionRows result.1 ++
      if result.1 || result.2.zero then finishRows false
      else commitRows ++ finishRows true

private theorem comparisonBound (v : Limbs) : (compareRows v).length ≤ 13 := by
  unfold compareRows
  repeat first | split | decide +revert

theorem routeBound (v : Limbs) : (routeRows v).length ≤ encodings.length := by
  have h := comparisonBound v
  have hs (b : Bool) : (subtractionRows b).length ≤ 14 := by cases b <;> decide
  unfold routeRows
  split
  · decide +revert
  · rw [List.length_append, List.length_append]
    split
    · change 13 + ((compareRows v).length + 2) ≤ 52
      omega
    · have q := hs (order.subtract v).1
      rw [List.length_append]
      change 13 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length +
        (if (order.subtract v).1 || (order.subtract v).2.zero then finishRows false
        else commitRows ++ finishRows true).length)) ≤ 52
      split
      · change 13 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length + 2)) ≤ 52
        omega
      · change 13 + ((compareRows v).length + ((subtractionRows (order.subtract v).1).length + 10)) ≤ 52
        omega

structure Planned (p : Public) (s : Cpu) (v : Limbs) where
  final : Cpu
  plan : Plan p (routeRows v) s final
  returned : final.rip = p.returnPC
  status : final.regs.rax = (if (limbResult v).isSome then 0 else 2)
  stack : final.regs.rsp = p.stack + 8
  bytes : snapshot final.mem.read p.buffer =
    match limbResult v with
    | none => p.bytes
    | some chosen => toBE 32 chosen.value
  rollback : (limbResult v) = none → final.mem = s.mem

private theorem planCall (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    Nonempty (Planned (key (os := os) l s) s (readLimbs s.mem s.regs.rdi)) := by
  let p := key (os := os) l s
  let v := readLimbs s.mem p.buffer
  change Nonempty (Planned p s v)
  have asEntry : s.rip = p.entry := h.pc
  have ptr : reg s .rdi = p.buffer := rfl
  have stack : reg s .rsp = p.stack := rfl
  have ret : s.mem.readSize .q p.stack = p.returnPC := h.returnWord
  have returnWord {rows : List Nat} {t : Cpu} (path : Plan p rows s t) :
      t.mem.readSize .q p.stack = p.returnPC :=
    (planExec os p h.geometry rows s t path h.codeCanonical h.canonical
      h.image h.live ret).2.2.2.1.trans ret
  have sameEncoding : toBE 32 v.value = p.bytes := by
    rw [readLimbsValue, encode_decode]
    rfl
  let a := along p s readRows
  obtain ⟨pref, apc, limbs, aptr, astack, amem⟩ := readPlan p s asEntry ptr stack
  change Plan p readRows s a at pref
  change a.rip = address p.entry (if v.zero then 192 else 45) at apc
  change sourceLimbs a = v at limbs
  have aRet := returnWord pref
  by_cases zero : v.zero = true
  · simp only [zero, ↓reduceIte] at apc
    obtain ⟨finish, target, status, stk, mem⟩ := finishPlan p a false apc aptr astack aRet
    have correct : limbResult v = none := by simp [limbResult, zero]
    refine ⟨⟨_, ?_, target, ?_, stk, ?_, ?_⟩⟩
    · simpa [routeRows, zero] using pref.append finish
    · simpa [correct] using status
    · rw [correct, mem, amem]
      try rfl
    · intro _
      exact mem.trans amem
  · simp only [zero, ↓reduceIte] at apc
    let b := along p a (compareRows v)
    obtain ⟨comparison, bpc, blimbs, bptr, bstack, bmem⟩ := comparePlan p a apc aptr astack
    rw [limbs] at comparison bpc blimbs bptr bstack bmem
    change Plan p (compareRows v) a b at comparison
    have two := pref.append comparison
    have bRet := returnWord two
    by_cases low : v.le half = true
    · simp only [low, ↓reduceIte] at bpc
      obtain ⟨finish, target, status, stk, mem⟩ := finishPlan p b true bpc bptr bstack bRet
      have correct : limbResult v = some v := by simp [limbResult, zero, low]
      refine ⟨⟨_, ?_, target, ?_, stk, ?_, ?_⟩⟩
      · simpa [routeRows, zero, low, List.append_assoc] using two.append finish
      · simpa [correct] using status
      · rw [correct, mem, bmem, amem]
        exact sameEncoding.symm
      · simp [correct]
    · simp only [low, ↓reduceIte] at bpc
      let result := order.subtract v
      let c := along p b (subtractionRows result.1)
      obtain ⟨sub, cpc, climbs, cptr, cstack, cmem⟩ := subtractionPlan p b bpc bptr bstack
      rw [blimbs] at sub cpc climbs cptr cstack cmem
      change Plan p (subtractionRows result.1) b c at sub
      change c.rip = address p.entry (if result.1 || result.2.zero then 192 else 162) at cpc
      have three := two.append sub
      have cRet := returnWord three
      by_cases invalid : (result.1 || result.2.zero) = true
      · simp only [invalid, ↓reduceIte] at cpc
        obtain ⟨finish, target, status, stk, mem⟩ := finishPlan p c false cpc cptr cstack cRet
        have correct : limbResult v = none := by
          simp [limbResult, zero, low, result, invalid]
        refine ⟨⟨_, ?_, target, ?_, stk, ?_, ?_⟩⟩
        · have invalid' : ((order.subtract v).1 || (order.subtract v).2.zero) = true := invalid
          simpa only [routeRows, if_neg zero, if_neg low, if_pos invalid', List.append_assoc] using
            three.append finish
        · simpa [correct] using status
        · rw [correct, mem, cmem, bmem, amem]
          try rfl
        · intro _
          exact mem.trans (cmem.trans (bmem.trans amem))
      · simp only [invalid, ↓reduceIte] at cpc
        let d := along p c commitRows
        obtain ⟨commit, dpc, dptr, dstack, dmem⟩ := commitPlan p c cpc cptr cstack
        have four := three.append commit
        have dRet := returnWord four
        obtain ⟨finish, target, status, stk, mem⟩ := finishPlan p d true dpc dptr dstack dRet
        have correct : limbResult v = some result.2 := by simp [limbResult, zero, low, result, invalid]
        refine ⟨⟨_, ?_, target, ?_, stk, ?_, ?_⟩⟩
        · have invalid' : ¬ ((order.subtract v).1 || (order.subtract v).2.zero) = true := invalid
          simpa only [routeRows, if_neg zero, if_neg low, if_neg invalid', List.append_assoc] using
            four.append finish
        · simpa [correct] using status
        · rw [correct, mem, dmem, climbs]
          exact commitBytes _ _ _
        · simp [correct]

private noncomputable def certified (os : OS) (l : Load os.profile) (s : Cpu)
    (h : Loaded os l s) := Classical.choice (planCall os l s h)

private theorem certificateRun (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    let p := key (os := os) l s
    let v := readLimbs s.mem p.buffer
    let a := certified os l s h
    (registered os).run l s ((routeRows v).map (event p)) a.final ∧
      Frame s a.final ∧ MemFrame p s.mem a.final.mem := by
  let p := key (os := os) l s
  let a := certified os l s h
  obtain ⟨steps, frame, mem⟩ := planExec os p h.geometry _ s a.final a.plan h.codeCanonical h.canonical h.image h.live h.returnWord
  refine ⟨⟨steps, a.returned, ?_⟩, frame, mem⟩
  intro e present ret
  change e.pc = p.returnPC at ret
  have inside := (planFootprint os p h.geometry a.plan e present).1
  rw [ret] at inside
  exact h.geometry.returnOutside inside

private theorem replay (os : OS) (l : Load os.profile) (s t : Cpu) (trace : List Access)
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

private theorem specEffects (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    let p := key (os := os) l s
    let a := certified os l s h
    a.final.regs.rax = (reference p.bytes).1 ∧
    snapshot a.final.mem.read p.buffer = (reference p.bytes).2 ∧
    (a.final.regs.rax ≠ 0 → a.final.mem = s.mem) := by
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
  change a.final.regs.rax = (if (limbResult v).isSome then 0 else 2) at st
  change snapshot a.final.mem.read p.buffer =
    (match limbResult v with | none => p.bytes | some z => toBE 32 z.value) at bytes
  change (limbResult v) = none → a.final.mem = s.mem at rollback
  change a.final.regs.rax = (reference p.bytes).1 ∧
    snapshot a.final.mem.read p.buffer = (reference p.bytes).2 ∧
    (a.final.regs.rax ≠ 0 → a.final.mem = s.mem)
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
    refine ⟨?_, result.2.2.2.2.2, trivial⟩
    rw [result.2.1]
    exact (specEffects os l s h).2.1
  · intro l s trace t h run e live
    have result := replay os l s t trace h run
    rw [result.1] at live
    have fromPlan := planFootprint os _ h.geometry (certified os l s h).plan e live
    exact ⟨fromPlan.1, fromPlan.2.1, fromPlan.2.2.1⟩
  · intro l s trace t h run failed
    have result := replay os l s t trace h run
    rw [result.2.1] at failed ⊢
    change (certified os l s h).final.mem.read = s.mem.read
    rw [(specEffects os l s h).2.2 failed]
  · intro l s trace t h run
    have result := replay os l s t trace h run
    have unchanged := congrArg Cpu.ms result.2.2.1.2.2.2
    refine ⟨run.2.1, unchanged.trans h.live, ?_, result.2.2.1⟩
    rw [result.2.1]
    exact (certified os l s h).stack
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
    exact (planFootprint os _ h.geometry (certified os l s h).plan e inTrace).2.2.2

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.LowS.X86_64
