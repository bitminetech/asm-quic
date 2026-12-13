import Proofs.QuicDerSigGetARM64Results
import Proofs.QuicDerSigGetARM64TraceSites
import Proofs.QuicDerSigGetARM64ExactFrame
import Proofs.QuicDerSigGetComposition

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero region slice)
open Quic.DerIntGet.ARM64 (ByteFrame r64)
open Quic.Put24.Contract (Load)

theorem keepIntegerSaved {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s t : State} {start slot : Nat} {ret : Address}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (slotOK : slot = 0 ∨ slot = 32)
    (saved : SavedWords g.state (key (os := os) l g.state) s)
    (stack : s.sp = g.state.sp - 80) (sp : t.sp = s.sp)
    (final : t.mem = Quic.DerIntGet.ARM64.finalMem
      (integerPublic (key (os := os) l g.state) ret start slot) s.mem)
    (footprint : let q := integerPublic (key (os := os) l g.state) ret start slot
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a)
        s.mem t.mem) :
    SavedWords g.state (key (os := os) l g.state) t := by
  have word (off : Nat) (fits : off + 8 ≤ 80) (beside : off + 8 ≤ 48 ∨ 56 ≤ off) :
      t.mem.read64 (address t.sp off) = s.mem.read64 (address s.sp off) := by
    rw [sp]
    apply footprint.read64
    intro i hi
    rw [stack]
    exact integerAvoidsStackWord h (start := start) (ret := ret) enough slotOK off i fits beside hi
  have fp : t.mem.read64 t.sp = r64 g.state (.gpr 29) := by
    have eq := word 0 (by decide) (by decide)
    rw [address_zero, address_zero] at eq
    exact eq.trans saved.fp
  exact ⟨fp,
    (word 8 (by decide) (by decide)).trans saved.lr,
    (word 56 (by decide) (by decide)).trans saved.input,
    (word 64 (by decide) (by decide)).trans saved.found,
    (word 72 (by decide) (by decide)).trans saved.signature,
    by intro j hj; rw [sp, final]; exact integerFinalReadable _ _ _ _ (saved.readable j hj)⟩

theorem transportSaved {p : Public} {initial s t : State}
    (saved : SavedWords initial p s) (sp : t.sp = s.sp) (mem : t.mem = s.mem) :
    SavedWords initial p t := by
  constructor <;> rw [sp, mem]
  exact saved.fp
  exact saved.lr
  exact saved.input
  exact saved.found
  exact saved.signature
  exact saved.readable

theorem keepOffsetStoreSaved {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s t : State} {v : Address}
    (saved : SavedWords g.state (key (os := os) l g.state) s)
    (stack : s.sp = g.state.sp - 80) (sp : t.sp = s.sp)
    (mem : t.mem = s.mem.write64 (address s.sp 24) v) :
    SavedWords g.state (key (os := os) l g.state) t := by
  let p := key (os := os) l g.state
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : (region s.sp 80).Valid := by
    rw [stack]
    simpa [Public.stack, size] using h.geometry.valid (p.stack os.profile) (by simp [p])
  have word (off : Nat) (fits : off + 8 ≤ 80) (apart : 24 + 8 ≤ off ∨ off + 8 ≤ 24) :
      t.mem.read64 (address t.sp off) = s.mem.read64 (address s.sp off) := by
    rw [mem, sp]
    exact frameWordOther s.sp s.mem v 24 off apart (by decide) fits valid
  have fp : t.mem.read64 t.sp = r64 g.state (.gpr 29) := by
    have eq := word 0 (by decide) (by decide)
    rw [address_zero, address_zero] at eq
    exact eq.trans saved.fp
  exact ⟨fp,
    (word 8 (by decide) (by decide)).trans saved.lr,
    (word 56 (by decide) (by decide)).trans saved.input,
    (word 64 (by decide) (by decide)).trans saved.found,
    (word 72 (by decide) (by decide)).trans saved.signature,
    by intro j hj; rw [mem, sp]; exact writeWordReadable _ _ _ (saved.readable j hj)⟩

theorem savedRestore {p : Public} {initial s : State} (saved : SavedWords initial p s)
    (sp : s.sp = initial.sp - 80) (live : s.status = .Running) :
    RestoreReady initial s :=
  ⟨sp, saved.fp, saved.lr, by simpa only [Nat.mul_zero, address_zero] using saved.readable 0 (by decide),
    saved.readable 1 (by decide), live⟩

theorem finishMarked {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (pc : s.pc = address l.actualEntry 192)
    (saved : SavedWords g.state (key (os := os) l g.state) s)
    (entry : s.sp = g.state.sp - 80) (live : s.status = .Running)
    (enough : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (publicationTrace p ++ returnTrace p) s t ∧
      t.pc = p.continuation ∧ t.sp = p.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 0 ∧ t.mem.read64 p.found = r64 s .x9 ∧
      ByteFrame (region p.found 8).Contains s.mem t.mem ∧
      t.regs.read 29 = g.state.regs.read 29 ∧ t.regs.read 30 = g.state.regs.read 30 := by
  let p := key (os := os) l g.state
  obtain ⟨b, publish, atRestore, restore, status, mem, image, _⟩ :=
    publishFound h pc (savedRestore saved entry live) saved.found (saved.readable 8 (by decide)) enough frame
  obtain ⟨t, tail, pcT, sp, sameMem, running, fp, lr, other⟩ := restoreReturn h atRestore restore image
  have frameOut : ByteFrame (region p.found 8).Contains s.mem t.mem := by
    rw [sameMem, mem]
    apply ByteFrame.word
    intro i hi
    have valid : (region p.found g.extents.found).Valid := h.geometry.valid _ (by simp [p])
    have enoughExtent := Nat.le_trans enough h.geometry.declared.2.1
    exact Quic.DerIntGet.contains_of_index _ (Quic.DerIntGet.valid_mono enoughExtent valid) hi
  refine ⟨t, appendStable publish tail, pcT, sp, running, ?_, ?_, frameOut, fp, lr⟩
  · change t.regs.read 0 = 0
    rw [other 0 (by decide) (by decide)]
    exact status
  · rw [sameMem, mem, Quic.DerIntGet.ARM64.readWordWrite]

theorem keepScalarSlice {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {m t : Memory} {offset : Nat}
    (enoughFound : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (enoughSig : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (which : offset = 0 ∨ offset = 32)
    (frame : let p := key (os := os) l g.state
      ByteFrame (fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a) m t) :
    let p := key (os := os) l g.state
    slice t.read8 (address p.signature offset) 32 =
      slice m.read8 (address p.signature offset) 32 := by
  let p := key (os := os) l g.state
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = p.stackWritable := by simp [Public.stack, Public.stackWritable, size]
  have signatureValid : (region p.signature g.extents.signature).Valid := h.geometry.valid _ (by simp [p])
  have extent := Nat.le_trans enoughSig h.geometry.declared.2.2
  have found := Nat.le_trans enoughFound h.geometry.declared.2.1
  change slice t.read8 (address p.signature offset) 32 = slice m.read8 (address p.signature offset) 32
  unfold slice
  apply List.map_congr_left
  intro i hi
  have bound : i < 32 := List.mem_range.mp hi
  apply congrArg UInt8.ofBitVec
  apply frame.read8
  rw [Quic.DerIntGet.address_add]
  have valid : offset + i < g.extents.signature := by
    rcases which with rfl | rfl <;> omega
  have inSig := Quic.DerIntGet.contains_of_index _ signatureValid valid
  intro union
  rcases union with inStack | inFound
  · exact h.geometry.writableDisjoint.2.2 _ inSig (stack.symm ▸ inStack)
  · exact h.geometry.writableDisjoint.1 _ (Quic.DerIntGet.contains_mono found inFound) inSig

theorem acceptedFormula {p : Public} (count : p.bytes.length = p.count)
    (bounded : 8 ≤ p.count ∧ p.count ≤ 72) (head : sequencePassed p) :
    read p.bytes =
      match (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 with
      | some ⟨next, some r⟩ =>
        match (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 with
        | some ⟨last, some s⟩ => ⟨last == p.count, some r, some s⟩
        | _ => ⟨false, some r, none⟩
      | _ => ⟨false, none, none⟩ := by
  rw [← integer_results]
  have goodCount : ¬(p.bytes.length < 8 ∨ 72 < p.bytes.length) := by rw [count]; omega
  have present : 0 < p.bytes.length := by rw [count]; omega
  have tag : p.bytes[0]? = some 48 := by
    rw [List.getElem?_eq_getElem present]
    congr 1
    have nat := head.1
    rw [List.getElem?_eq_getElem present, Option.getD_some] at nat
    have eq : p.bytes[0].toBitVec = (48 : UInt8).toBitVec := BitVec.eq_of_toNat_eq nat
    exact congrArg UInt8.ofBitVec eq
  have length :
      (p.bytes[1]?.getD 0).toNat = p.bytes.length - 2 := by
    rw [count]
    exact head.2
  unfold fromIntegerResults
  rw [if_neg goodCount, if_neg (fun bad => bad.elim (fun e => e tag) (fun e => e length)), count]
  cases h : (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 with
  | none => rfl
  | some v => cases v with | mk next opt => cases opt <;> rfl

def integerNext (p : Public) (start : Nat) : Nat :=
  ((Quic.DerIntGet.reference p.bytes p.count start 8 32).2.map (·.next)).getD 0

def acceptedTrace (p : Public) : List Access :=
  let next := integerNext p 2
  headerTrace p ++ firstSetupTrace p ++ [⟨address p.entry 116, none, none⟩] ++
  Quic.DerIntGet.ARM64.traceArm (integerPublic p (address p.entry 120) 2 0) ++ nextTrace p ++
  (if next = 0 then [⟨address p.entry 188, none, none⟩] else
    secondSetupTrace p ++ [⟨address p.entry 152, none, none⟩] ++
    Quic.DerIntGet.ARM64.traceArm (integerPublic p (address p.entry 156) next 32) ++
    finalCheckTrace p (decide (integerNext p next = p.count))) ++ (publicationTrace p ++ returnTrace p)

structure PublishedResult (p : Public) (t : State) : Prop where
  pc : t.pc = p.continuation
  sp : t.sp = p.sp
  live : t.status = .Running
  status : t.readReg64 .x0 = 0
  found : t.mem.read64 p.found = if (read p.bytes).found then 1 else 0
  r : ∀ r, (read p.bytes).r = some r → slice t.mem.read8 p.signature 32 = r
  s : ∀ s, (read p.bytes).s = some s → slice t.mem.read8 (address p.signature 32) 32 = s

theorem executePublishedHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registeredEntry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile)
    (firstRegistered : address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (secondRegistered : address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (enoughFound : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (enoughScalar : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (bounded : 8 ≤ (key (os := os) l g.state).count ∧ (key (os := os) l g.state).count ≤ 72)
    (passes : sequencePassed (key (os := os) l g.state)) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (acceptedTrace p) g.state t ∧ PublishedResult p t ∧
      ByteFrame (PublicationWrites p) g.state.mem t.mem ∧
      MappedCalls (os := os) l g (acceptedTrace p) ⟨t, g.extents⟩ ∧ Frame g.state t := by
  let p := key (os := os) l g.state
  let base := l.actualEntry
  let integer := integerActual l
  have captured : p.bytes.length = p.count := h.geometry.captured
  have formula := acceptedFormula captured bounded passes
  obtain ⟨_, start, entry, finish, es, _, setup, bl, firstMapped, run, pc, live, _, sp, prep, saved,
    localFrame, firstTraceExact, _, outputs, footprint, published⟩ :=
    executeFirst h ⟨registeredEntry, firstRegistered⟩ enoughFound enoughScalar bounded passes
  let next := finish.mem.read64 (address finish.sp 48)
  have maxCount : p.count ≤ 72 := bounded.2
  have firstSp : finish.sp = p.sp - 80 := sp.trans prep.stack
  obtain ⟨maxNext, noR, hasR⟩ := integerPublication captured (by decide : 0 < 2)
    (Nat.le_trans (by decide : 2 ≤ 8) bounded.1) maxCount firstSp published
  have savedOne := keepIntegerSaved h enoughScalar (Or.inl rfl) saved prep.stack sp outputs footprint
  obtain ⟨args, grant⟩ := recoverSecondInputs h enoughScalar prep saved sp outputs footprint
  have safe := integerPostFrame h enoughScalar (Or.inl rfl)
    (localFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl)) footprint
  obtain ⟨after, advance, ready, route⟩ := nextGate h pc firstSp live safe grant
  have before := appendStable (appendStable (appendStable setup bl) run) advance
  rw [firstTraceExact] at before
  have afterSp : after.sp = finish.sp := ready.sp.trans firstSp.symm
  have savedAfter := transportSaved savedOne afterSp ready.mem
  have afterSafe : ByteFrame (LocalWrites p g.extents) g.state.mem after.mem := ready.mem.symm ▸ safe
  change after.pc = address p.entry (if next = 0 then 188 else 128) at route
  by_cases zero : next = 0
  · have zeroNat : next.toNat = 0 := by rw [zero]; rfl
    have readback : read p.bytes = ⟨false, none, none⟩ := by rw [formula, noR zeroNat]
    have rejectPC : after.pc = address base 188 := by simpa only [if_pos zero] using route
    obtain ⟨marked, marker, mark, atPublish⟩ := rejectMarker
      (integer := integer) (wrapperImageOfFrame h afterSafe) ready.live rejectPC
    obtain ⟨t, tail, pc', sp', running, status, found, tailFrame, fp, lr⟩ := finishMarked h atPublish
      (transportSaved savedAfter mark.sp mark.mem) (mark.sp.trans ready.sp)
      (mark.live.trans ready.live) enoughFound (mark.mem.symm ▸ afterSafe)
    have nextVal : integerNext p 2 = 0 := by simp [integerNext, noR zeroNat]
    have path := appendStable (appendStable before marker) tail
    refine ⟨t, ?_, ⟨pc', sp', running, status, ?_, ?_, ?_⟩, ?_, ?_, path.2.abi sp' fp lr⟩
    · change StableExecutes base integer (acceptedTrace p) g.state t
      simpa only [acceptedTrace, nextVal, if_pos rfl] using path
    · rw [found, mark.word, readback]
      rfl
    · change ∀ r, (read p.bytes).r = some r → _
      simp [readback]
    · change ∀ s, (read p.bytes).s = some s → _
      simp [readback]
    · have firstFrame := exactScalarFrame h (start := 2) enoughScalar (Or.inl rfl)
        (Or.inl rfl) outputs (by
          intro v outcome someScalar
          have eq := (Option.some.inj ((noR zeroNat).symm.trans outcome)).symm
          rw [eq] at someScalar
          contradiction)
      have through : ByteFrame (PublicationWrites p) g.state.mem finish.mem :=
        (localFrame.mono (fun _ => Or.inl)).trans firstFrame
      have upToMark : marked.mem = finish.mem := mark.mem.trans ready.mem
      exact (upToMark.symm ▸ through).trans (tailFrame.mono (fun _ a => Or.inr (Or.inl a)))
    · let a := headerTrace p ++ firstSetupTrace p ++ [⟨address p.entry 116, none, none⟩]
      let b := nextTrace p ++ [⟨address p.entry 188, none, none⟩] ++ (publicationTrace p ++ returnTrace p)
      have firstWrapper : WrapperRun (os := os) l a g.state entry :=
        wrapperRunOfSites h (appendStable setup bl) (appendSites (appendSites (headerSites p) (firstSetupSites p))
          (fixedSite p 116 (by decide) (by decide) _ _))
      have lastWrapper : WrapperRun (os := os) l b finish t :=
        wrapperRunOfSites h (appendStable (appendStable advance marker) tail)
          (appendSites (appendSites (nextSites p) (fixedSite p 188 (by decide) (by decide) _ _))
            (publicationSites p))
      refine Or.inr (Or.inl ⟨a, es, b, entry, finish, ?_, firstWrapper, firstMapped, lastWrapper⟩)
      change acceptedTrace p = a ++ es ++ b

      simp only [acceptedTrace, nextVal, a, b, firstTraceExact, List.append_assoc] <;> rfl
  · have posNext : 0 < next.toNat := by
      apply Nat.pos_of_ne_zero
      intro empty
      exact zero (BitVec.eq_of_toNat_eq empty)
    obtain ⟨r, firstReference, rValue⟩ := hasR posNext
    have pcAfter : after.pc = address p.entry 128 := by simpa only [if_neg zero] using route
    have argsAfter : SecondInputs p after := by
      exact ⟨by rw [ready.mem, afterSp]; exact args.count,
        by rw [ready.mem, afterSp]; exact args.nextCapacity,
        by rw [ready.mem, afterSp]; exact args.magnitudeCapacity,
        by rw [ready.mem, afterSp]; exact args.input,
        by rw [ready.mem, afterSp]; exact args.signature,
        by intro j hj apart; rw [ready.mem, afterSp]; exact args.readable j hj apart⟩
    obtain ⟨_, startTwo, entryTwo, finishTwo, secondTrace, _, setupTwo, blTwo, secondMapped, runTwo, retTwo, liveTwo,
      _, spTwo, prepTwo, beforeTwo, stackOnly, offsetStore, secondTraceExact, outputsTwo, writesTwo, outputTwo⟩ :=
      executeSecond h ⟨registeredEntry, secondRegistered⟩ enoughScalar ready pcAfter argsAfter afterSafe
    have argsStill := keepOffsetStoreSaved h savedAfter ready.sp (prepTwo.stack.trans ready.sp.symm) offsetStore
    have savedTwo := keepIntegerSaved h enoughScalar (Or.inr rfl) argsStill prepTwo.stack spTwo outputsTwo writesTwo
    have finalSp : finishTwo.sp = p.sp - 80 := spTwo.trans prepTwo.stack
    have finalFrame := integerPostFrame h enoughScalar (Or.inr rfl) beforeTwo writesTwo
    have countStable : (finishTwo.mem.read64 (address finishTwo.sp 16)).toNat = p.count := by
      rw [spTwo]
      have same : finishTwo.mem.read64 (address startTwo.sp 16) =
          startTwo.mem.read64 (address startTwo.sp 16) := by
        apply writesTwo.read64
        intro i hi
        rw [prepTwo.stack]
        exact integerAvoidsStackWord h enoughScalar (Or.inr rfl) 16 i (by decide) (by decide) hi
      rw [same]
      exact prepTwo.count
    have aligned : finishTwo.spAligned = true := by
      apply spAlignedOf
      rw [finalSp]
      exact frameBaseAligned h.stackAligned
    obtain ⟨marked, compare, mark, atPublish⟩ := matchEnd (integer := integer)
      (p := p) (wrapperImageOfFrame h finalFrame) liveTwo retTwo rfl finalSp aligned
      (savedTwo.readable 6 (by decide)) (savedTwo.readable 2 (by decide))
    obtain ⟨t, tail, pc', sp', running, status, found, publicationFrame, fp, lr⟩ :=
      finishMarked h atPublish (transportSaved savedTwo mark.sp mark.mem) (mark.sp.trans finalSp)
        (mark.live.trans liveTwo) enoughFound (mark.mem.symm ▸ finalFrame)
    let last := (finishTwo.mem.read64 (address finishTwo.sp 48)).toNat
    obtain ⟨_, noS, hasS⟩ := integerPublication captured posNext maxNext maxCount finalSp outputTwo
    have resultRef : (t.mem.read64 p.found) = if decide (last = p.count) then 1 else 0 := by
      rw [found, mark.word, countStable]
    have outR : slice t.mem.read8 p.signature 32 = r := by
      have retained := (keepScalarSlice h enoughFound enoughScalar (Or.inl rfl)
        (publicationFrame.mono (Q := fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
          (fun _ => Or.inr)))
      change slice t.mem.read8 (address p.signature 0) 32 =
        slice marked.mem.read8 (address p.signature 0) 32 at retained
      rw [address_zero, mark.mem] at retained
      rw [retained, firstScalarStable h enoughScalar writesTwo]
      have stackFrame := stackOnly.mono (Q := fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
        (fun _ => Or.inl)
      have same := keepScalarSlice h enoughFound enoughScalar (Or.inl rfl) stackFrame
      change slice startTwo.mem.read8 (address p.signature 0) 32 =
        slice after.mem.read8 (address p.signature 0) 32 at same
      rw [address_zero, ready.mem] at same
      rw [same]
      simpa only [address_zero] using rValue
    have secondFormula : read p.bytes =
        match (Quic.DerIntGet.reference p.bytes p.count next.toNat 8 32).2 with
        | some ⟨used, some v⟩ => ⟨used == p.count, some r, some v⟩
        | _ => ⟨false, some r, none⟩ := by
      rw [formula, firstReference]
    have countPositive : 0 < p.count := Nat.lt_of_lt_of_le (by decide : 0 < 8) bounded.1
    have nextVal : integerNext p 2 = next.toNat := by simp [integerNext, firstReference, next]
    have lastVal : integerNext p next.toNat = last := by
      by_cases empty : last = 0
      · simp [integerNext, noS empty, empty]
      · obtain ⟨v, secondReference, _⟩ := hasS (Nat.pos_of_ne_zero empty)
        simp [integerNext, secondReference, last]
    have full := appendStable (appendStable (appendStable (appendStable (appendStable before setupTwo) blTwo) runTwo) compare) tail
    rw [secondTraceExact, countStable] at full
    refine ⟨t, ?_, ⟨pc', sp', running, status, ?_, ?_, ?_⟩, ?_, ?_, full.2.abi sp' fp lr⟩
    · change StableExecutes base integer (acceptedTrace p) g.state t
      simp only [acceptedTrace, nextVal, if_neg (Nat.ne_of_gt posNext), lastVal, List.append_assoc]
      simpa only [List.append_assoc] using full
    · by_cases empty : last = 0
      · have rr : read p.bytes = ⟨false, some r, none⟩ := by
          rw [secondFormula, noS empty]
        have no : last ≠ p.count := by rw [empty]; exact Nat.ne_of_lt countPositive
        rw [resultRef, rr]
        simp [no]
      · obtain ⟨v, secondReference, _⟩ := hasS (Nat.pos_of_ne_zero empty)
        have rr : read p.bytes = ⟨last == p.count, some r, some v⟩ := by
          rw [secondFormula, secondReference]
        rw [resultRef, rr]
        simp only [beq_iff_eq]
        by_cases equalEnd : last = p.count <;> simp [equalEnd]
    · intro value wanted
      change (read p.bytes).r = some value at wanted
      have rr : (read p.bytes).r = some r := by
        rw [secondFormula]
        cases h : (Quic.DerIntGet.reference p.bytes p.count next.toNat 8 32).2 with
        | none => rfl
        | some v => cases v with | mk last opt => cases opt <;> rfl
      rw [rr] at wanted
      exact (Option.some.inj wanted) ▸ outR
    · intro value wanted
      change (read p.bytes).s = some value at wanted
      by_cases empty : last = 0
      · rw [secondFormula, noS empty] at wanted
        contradiction
      · obtain ⟨v, secondReference, scalarBytes⟩ := hasS (Nat.pos_of_ne_zero empty)
        rw [secondFormula, secondReference] at wanted
        have eq : v = value := Option.some.inj wanted
        have stable := keepScalarSlice h enoughFound enoughScalar (Or.inr rfl)
          (publicationFrame.mono (Q := fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
            (fun _ => Or.inr))
        change slice t.mem.read8 (address p.signature 32) 32 =
          slice marked.mem.read8 (address p.signature 32) 32 at stable
        change slice t.mem.read8 (address p.signature 32) 32 = value
        rw [stable, mark.mem, scalarBytes, eq]
    · have rSome : (read p.bytes).r.isSome = true := by
        rw [secondFormula]
        cases h : (Quic.DerIntGet.reference p.bytes p.count next.toNat 8 32).2 with
        | none => rfl
        | some v => cases v with | mk last opt => cases opt <;> rfl
      have firstFrame := exactScalarFrame h (start := 2) enoughScalar (Or.inl rfl) (Or.inl rfl)
        outputs (fun _ _ _ => rSome)
      have secondFrame := exactScalarFrame h (start := next.toNat) enoughScalar (Or.inr rfl)
        (Or.inr rfl) outputsTwo (by
          intro v same someScalar
          change (read p.bytes).s.isSome = true
          rw [secondFormula, same]
          cases option : v.magnitude with
          | none => rw [option] at someScalar; contradiction
          | some bytes => cases v with | mk k opt => simp_all)
      have throughFirst : ByteFrame (PublicationWrites p) g.state.mem finish.mem :=
        (localFrame.mono (fun _ => Or.inl)).trans firstFrame
      have throughAdvance : ByteFrame (PublicationWrites p) g.state.mem after.mem :=
        ready.mem.symm ▸ throughFirst
      have throughSetup := throughAdvance.trans (stackOnly.mono (fun _ => Or.inl))
      have throughSecond := throughSetup.trans secondFrame
      exact (mark.mem.symm ▸ throughSecond).trans
        (publicationFrame.mono (fun _ a => Or.inr (Or.inl a)))

    · let a := headerTrace p ++ firstSetupTrace p ++ [⟨address p.entry 116, none, none⟩]
      let b := nextTrace p ++ secondSetupTrace p ++ [⟨address p.entry 152, none, none⟩]
      let c := finalCheckTrace p (decide (last = p.count)) ++ (publicationTrace p ++ returnTrace p)
      have firstWrapper : WrapperRun (os := os) l a g.state entry :=
        wrapperRunOfSites h (appendStable setup bl) (appendSites (appendSites (headerSites p) (firstSetupSites p))
          (fixedSite p 116 (by decide) (by decide) _ _))
      have midWrapper : WrapperRun (os := os) l b finish entryTwo :=
        wrapperRunOfSites h (appendStable (appendStable advance setupTwo) blTwo)
          (appendSites (appendSites (nextSites p) (secondSetupSites p))
            (fixedSite p 152 (by decide) (by decide) _ _))
      have tailWrapper : WrapperRun (os := os) l c finishTwo t := by
        rw [countStable] at compare
        exact wrapperRunOfSites h (appendStable compare tail)
          (appendSites (finalCheckSites p _) (publicationSites p))
      refine Or.inr (Or.inr ⟨a, es, b, secondTrace, c, entry, finish, entryTwo, finishTwo, ?_,
        firstWrapper, firstMapped, midWrapper, secondMapped, tailWrapper⟩)
      change acceptedTrace p = a ++ es ++ b ++ secondTrace ++ c

      simp only [acceptedTrace, nextVal, if_neg (Nat.ne_of_gt posNext), lastVal, a, b, c, firstTraceExact,
        secondTraceExact, List.append_assoc] <;> rfl

end Quic.DerSigGet.ARM64
