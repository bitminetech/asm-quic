import Proofs.QuicDerSigGetRISCV64Sites

set_option maxRecDepth 1000000
set_option maxHeartbeats 1200000

namespace Quic.DerSigGet.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address address_zero region slice)

def fullRejectTrace (p : Public) : List Access := headerTrace p ++ rejectTrace p

def finishTrace (p : Public) (last : Nat) : List Access :=
  endTrace p ++ if last = p.count then successTrace p else rejectTrace p

def acceptedTrace (p : Public) : List Access :=
  let next := integerNext p 2
  firstCallTrace p ++ firstIntegerTrace p ++
    if next = 0 then nextTrace p ++ rejectTrace p
    else secondCallTrace p ++ secondIntegerTrace p next ++ finishTrace p (integerNext p next)

structure PublishedResult (p : Public) (g : Invocation) (s : RAMMachine) : Prop where
  found : liveWord g s p.found = if (read p.bytes).found then 1 else 0
  first : ∀ r, (read p.bytes).r = some r → slice (liveByte g s) p.signature 32 = r
  second : ∀ s', (read p.bytes).s = some s' → slice (liveByte g s) (address p.signature 32) 32 = s'

theorem emptyResult {p g s} (rr : read p.bytes = ⟨false, none, none⟩)
    (found : liveWord g s p.found = 0) : PublishedResult p g s := by
  exact ⟨by rw [found, rr]; rfl, by simp [rr], by simp [rr]⟩

theorem executeRejectedHeader {l g} (h : Loaded l g)
    (sized : ¬ short (key l g)) (enough : 8 ≤ (key l g).foundCapacity)
    (invalid : badCount (key l g) ∨ ¬ sequencePassed (key l g)) :
    let p := key l g
    ∃ t, WrapperRun l (fullRejectTrace p) g.machine t ∧ ReturnState l g t 0 ∧
      PublishedResult p g t ∧ ByteFrame g (PublicationWrites p) g.machine t := by
  let p := key l g
  obtain ⟨m, _, header, stage, regs, args, frame⟩ := executeHeader h sized
  rw [if_pos invalid] at stage
  obtain ⟨t, run, ret, found, scope⟩ := reject stage h regs.stack args enough
  have rr : read p.bytes = ⟨false, none, none⟩ := rejectedFormula h.geometry.captured invalid
  exact ⟨t, wrapperRunOfSites h (header.append run) (appendSites (headerSites p) (rejectSites p)),
    ret, emptyResult rr found, (frame.mono (fun _ => Or.inl)).trans
      (scope.mono (fun _ a => Or.inr (Or.inl a)))⟩

theorem executePublishedHeader {l g} (h : Loaded l g) (registration : RegisteredInteger)
    (sized : ¬ short (key l g)) (valid : ¬ (badCount (key l g) ∨ ¬ sequencePassed (key l g)))
    (enough : let p := key l g; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity)
    (bounded : let p := key l g; 8 ≤ p.count ∧ p.count ≤ 72)
    (passes : sequencePassed (key l g)) :
    let p := key l g
    ∃ t, Executes (acceptedTrace p) g.machine t ∧ ReturnState l g t 0 ∧ PublishedResult p g t ∧
      ByteFrame g (PublicationWrites p) g.machine t ∧
      MappedCalls l g (acceptedTrace p) {g with machine := t} := by
  let p := key l g
  have captured : p.bytes.length = p.count := h.geometry.captured
  have formula := acceptedFormula captured bounded passes
  obtain ⟨u, pre, first, _, before, firstMapped, firstRun, a128, sp, firstOutput, firstWrites,
    inputStack, firstArgs⟩ := executeFirst h registration sized valid enough.2 bounded.2
  have firstWrapper := wrapperRunOfSites h before (firstCallSites p)
  let next := (savedWord p g first 4).toNat
  have startBound : 2 ≤ p.count := Nat.le_trans (by decide : 2 ≤ 8) bounded.1
  obtain ⟨nextBound, noR, hasR⟩ := integerPublication captured (start := 2)
    (by decide) startBound bounded.2 firstOutput
  change next ≤ p.count at nextBound
  change (next = 0 → _) at noR
  change 0 < next → ∃ r,
    (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 = some ⟨next, some r⟩ ∧
    slice (liveByte g first) (address p.signature 0) 32 = r at hasR
  by_cases zero : next = 0
  · have rr : read p.bytes = ⟨false, none, none⟩ := by rw [formula, noR zero]
    have nextVal : integerNext p 2 = 0 := by simp [integerNext, noR zero]
    obtain ⟨m, gate, stage, memM⟩ := firstNext a128 h sp
    have z : savedWord p g first 4 = 0 := BitVec.eq_of_toNat_eq zero
    change Stage l g m (if savedWord p g first 4 = 0 then 192 else 136) _ _ at stage
    rw [if_pos z] at stage
    obtain ⟨t, after, ret, found, scope⟩ := reject stage h sp (firstArgs.saved.mem memM) enough.1
    have firstFrame := exactScalarFrame h.geometry (slot := 0) (Or.inl rfl) firstWrites (by
      intro v outcome scalar
      rw [noR zero] at outcome
      have empty : v.magnitude = none := congrArg Quic.DerIntGet.Result.magnitude (Option.some.inj outcome).symm
      simp [empty] at scalar)
    have through := ((inputStack.mono (fun _ => Or.inl)).trans firstFrame).memRight memM
    have outputFrame := through.trans (scope.mono (fun _ a => Or.inr (Or.inl a)))
    let tail := nextTrace p ++ rejectTrace p
    have runTail := wrapperRunOfSites h (gate.append after) (appendSites (nextSites p) (rejectSites p))
    have path : acceptedTrace p = firstCallTrace p ++ firstIntegerTrace p ++ tail := by
      simp only [acceptedTrace, nextVal, if_true, tail]
    refine ⟨t, ?_, ret, emptyResult rr found, outputFrame, Or.inr (Or.inl
      ⟨firstCallTrace p, firstIntegerTrace p, tail, u, first, path, firstWrapper, firstMapped, runTail⟩)⟩
    rw [path]
    exact (before.append firstRun).append runTail.1
  · have pos : 0 < next := Nat.pos_of_ne_zero zero
    obtain ⟨r, firstRef, rValue⟩ := hasR pos
    have nextVal : integerNext p 2 = next := by simp [integerNext, firstRef, next]
    obtain ⟨v, _, last, _, between, secondMapped, secondRun, a164, sp', lastOutput,
      lastWrites, stackOnly, lastArgs⟩ := executeSecond h registration enough.2 a128 sp firstArgs zero
    let finish := (savedWord p g last 4).toNat
    obtain ⟨_, noS, hasS⟩ := integerPublication captured pos nextBound bounded.2 lastOutput
    change (finish = 0 → _) at noS
    change 0 < finish → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 = some ⟨finish, some scalar⟩ ∧
      slice (liveByte g last) (address p.signature 32) 32 = scalar at hasS
    have lastVal : integerNext p next = finish := by
      by_cases empty : finish = 0
      · simp [integerNext, noS empty, empty]
      · obtain ⟨scalar, outcome, _⟩ := hasS (Nat.pos_of_ne_zero empty)
        simp [integerNext, outcome, finish]
    have formulaTwo : read p.bytes =
        match (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 with
        | some ⟨used, some s⟩ => ⟨used == p.count, some r, some s⟩
        | _ => ⟨false, some r, none⟩ := by
      rw [formula, firstRef]
      rfl
    obtain ⟨t, tailRun, ret, found, publishFrame⟩ :=
      compareEnd a164 h sp' lastArgs.saved enough.1 lastArgs.count
    have rSome : (read p.bytes).r = some r := by
      rw [formulaTwo]
      cases outcome : (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 with
      | none => rfl
      | some out => cases out with | mk endAt scalar => cases scalar <;> rfl
    have kept := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inl rfl)
      (stackOnly.mono (fun _ => Or.inl))
    have publicationR := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inl rfl)
      (publishFrame.mono (fun _ => Or.inr))
    rw [address_zero] at rValue kept publicationR
    have firstSlice : slice (liveByte g t) p.signature 32 = r := by
      rw [publicationR, secondKeepsFirst h.geometry enough.2 lastWrites, kept, rValue]
    have foundValue : liveWord g t p.found = if (read p.bytes).found then 1 else 0 := by
      rw [found]
      change (if finish = p.count then 1 else 0) = _
      by_cases empty : finish = 0
      · have different : finish ≠ p.count := by
          have minimum : 8 ≤ p.count := bounded.1
          omega
        rw [formulaTwo, noS empty]
        simp [different]
      · obtain ⟨scalar, outcome, _⟩ := hasS (Nat.pos_of_ne_zero empty)
        rw [formulaTwo, outcome]
        simp [beq_iff_eq]
    have secondSlice (s) (wanted : (read p.bytes).s = some s) :
        slice (liveByte g t) (address p.signature 32) 32 = s := by
      by_cases empty : finish = 0
      · rw [formulaTwo, noS empty] at wanted
        change (none : Option (List UInt8)) = some s at wanted
        cases wanted
      · obtain ⟨scalar, outcome, value⟩ := hasS (Nat.pos_of_ne_zero empty)
        rw [formulaTwo, outcome] at wanted
        have eq : scalar = s := Option.some.inj wanted
        have preserved := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inr rfl)
          (publishFrame.mono (fun _ => Or.inr))
        rw [preserved, value, eq]
    have result : PublishedResult p g t :=
      ⟨foundValue, fun _ eq => Option.some.inj (rSome.symm.trans eq) ▸ firstSlice, secondSlice⟩
    have frameFirst := exactScalarFrame h.geometry (slot := 0) (Or.inl rfl) firstWrites (by
      intro _ _ _
      rw [if_pos rfl, rSome]
      rfl)
    have frameLast := exactScalarFrame h.geometry (slot := 32) (Or.inr rfl) lastWrites (by
      rintro ⟨endAt, magnitude⟩ outcome magn
      cases magnitude with
      | none => exact False.elim (Bool.noConfusion magn)
      | some scalar =>
        rw [if_neg (by decide : 32 ≠ 0), formulaTwo, outcome]
        rfl)
    have upToFirst := (inputStack.mono (fun _ => Or.inl)).trans frameFirst
    have upToLast := (upToFirst.trans (stackOnly.mono (fun _ => Or.inl))).trans frameLast
    have finalFrame := upToLast.trans (publishFrame.mono (fun _ a => Or.inr (Or.inl a)))
    let tail := finishTrace p finish
    have endWrapper : WrapperRun l tail last t :=
      wrapperRunOfSites h tailRun (finishSites p (finish = p.count))
    have shape : acceptedTrace p =
        firstCallTrace p ++ firstIntegerTrace p ++ secondCallTrace p ++ secondIntegerTrace p next ++ tail := by
      simp only [acceptedTrace, nextVal, if_neg zero, lastVal, tail, List.append_assoc]
    have run : Executes (acceptedTrace p) g.machine t := by
      rw [shape]
      exact (((before.append firstRun).append between).append secondRun).append tailRun
    have mapped : MappedCalls l g (acceptedTrace p) {g with machine := t} :=
      Or.inr (Or.inr ⟨firstCallTrace p, firstIntegerTrace p, secondCallTrace p, secondIntegerTrace p next,
        tail, u, first, v, last, shape, firstWrapper, firstMapped,
        wrapperRunOfSites h between (secondCallSites p), secondMapped, endWrapper⟩)
    exact ⟨t, run, ret, result, finalFrame, mapped⟩

end Quic.DerSigGet.RISCV64
