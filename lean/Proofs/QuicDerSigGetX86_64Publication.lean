import Proofs.QuicDerSigGetX86_64Path

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero callReturn region slice)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

def rejectTrace (p : Public) : List Access :=
  headerTrace p ++ rejectMarkerTrace p ++ publicationTrace p

theorem executeRejectedHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (enough : let p := key (os := os) l g.cpu; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity)
    (invalid : let p := key (os := os) l g.cpu; (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p) :
    let p := key (os := os) l g.cpu
    ∃ t, WrapperRun (os := os) l (rejectTrace p) g.cpu t ∧ PublishedResult p t ∧
      ByteFrame (PublicationWrites p) g.cpu.mem t.mem ∧ Frame g.cpu t := by
  let p := key (os := os) l g.cpu
  obtain ⟨head, header, route, ready, scope, abi⟩ := validCapacityHeader h enough
  change (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p at invalid
  change head.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else
    if sequencePassed p then 82 else 193) at route
  have start : head.rip = address p.entry 193 := by
    rcases invalid with badCount | badSequence
    · simpa only [if_pos badCount] using route
    · simpa only [if_neg badSequence, ite_self] using route
  obtain ⟨marked, marker, atPublish, mark, same, stack, live, markerABI⟩ :=
    rejectMarker h start ready.live (scope.mono (fun _ => Or.inl))
  have pointer : marked.mem.readSize .q (address (frameAddress p) 48) = p.found := by
    rw [same, ready.mem, readSavedFound]
  have unchanged : ByteFrame p.stackWritable.Contains g.cpu.mem marked.mem := same.symm ▸ scope
  obtain ⟨t, published, pc, sp, active, pubABI, status, found, writes⟩ :=
    publishReturn h atPublish live (stack.trans ready.rsp) pointer enough.1
      (unchanged.mono (fun _ => Or.inl))
  have rr : read p.bytes = ⟨false, none, none⟩ := rejectedFormula h.geometry.captured invalid
  have result : PublishedResult p t := ⟨pc, sp, active, status, by rw [found, mark, rr]; rfl,
    by change ∀ r, (read p.bytes).r = some r → _; simp [rr],
    by change ∀ s, (read p.bytes).s = some s → _; simp [rr]⟩
  have sites := appendSites (appendSites (headerSites p) (rejectMarkerSites p)) (publicationSites p)
  exact ⟨t, wrapperRunOfSites h (append (append header marker) published) sites, result,
    (unchanged.mono (fun _ => Or.inl)).trans (writes.mono (fun _ a => Or.inr (Or.inl a))),
    abi.trans (markerABI.trans pubABI)⟩

theorem executePublishedHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registration : RegisteredInteger os)
    (enough : let p := key (os := os) l g.cpu; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity)
    (bounded : let p := key (os := os) l g.cpu; 8 ≤ p.count ∧ p.count ≤ 72)
    (passes : sequencePassed (key (os := os) l g.cpu)) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (acceptedTrace p) g.cpu t ∧ PublishedResult p t ∧
      ByteFrame (PublicationWrites p) g.cpu.mem t.mem ∧
      MappedCalls (os := os) l g (acceptedTrace p) {g with cpu := t} ∧ Frame g.cpu t := by
  let p := key (os := os) l g.cpu
  have captured : p.bytes.length = p.count := h.geometry.captured
  have formula := acceptedFormula captured bounded passes
  obtain ⟨u, first, before, firstMapped, firstRun, firstPC, firstLive, firstSP, firstABI,
    firstOutput, firstWrites, inputStack, firstScope, firstArgs⟩ := executeFirst h registration enough bounded passes
  let next := (first.mem.readSize .q (address (frameAddress p) 32)).toNat
  have startBound : 2 ≤ p.count := Nat.le_trans (by decide : 2 ≤ 8) bounded.1
  obtain ⟨nextBound, noR, hasR⟩ := integerPublication captured (start := 2)
    (by decide) startBound bounded.2 firstOutput
  change next ≤ p.count at nextBound
  change (next = 0 → _) at noR
  change 0 < next → ∃ r,
    (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 = some ⟨next, some r⟩ ∧
    slice first.mem.read (address p.signature 0) 32 = r at hasR
  by_cases zero : next = 0
  · have rr : read p.bytes = ⟨false, none, none⟩ := by rw [formula, noR zero]
    have nextVal : integerNext p 2 = 0 := by simp [integerNext, noR zero]
    obtain ⟨after, gate, route, _, same, rsp, live, gateABI⟩ :=
      nextGate h firstPC firstLive firstSP firstScope
    change after.rip = address p.entry (if next = 0 then 193 else 136) at route
    have reject : after.rip = address p.entry 193 := by simpa only [if_pos zero] using route
    have safe : ByteFrame (LocalWrites p g.extents) g.cpu.mem after.mem := same.symm ▸ firstScope
    obtain ⟨marked, marker, atPublish, mark, sameMark, markSP, markLive, markerABI⟩ :=
      rejectMarker h reject live safe
    have fullSame := sameMark.trans same
    have foundPointer : marked.mem.readSize .q (address (frameAddress p) 48) = p.found := by
      rw [fullSame]
      exact firstArgs.saved.found
    obtain ⟨t, publish, pc, sp, active, pubABI, status, found, pubFrame⟩ :=
      publishReturn h atPublish markLive (markSP.trans rsp) foundPointer enough.1 (sameMark.symm ▸ safe)
    have result : PublishedResult p t := ⟨pc, sp, active, status,
      by rw [found, mark, rr]; rfl,
      by change ∀ r, (read p.bytes).r = some r → _; simp [rr],
      by change ∀ s, (read p.bytes).s = some s → _; simp [rr]⟩
    have firstFrame : ByteFrame (PublicationWrites p) u.mem first.mem := exactScalarFrame h.geometry (slot := 0) (Or.inl rfl) firstWrites (by
      intro v outcome scalar
      rw [noR zero] at outcome
      have empty : v.magnitude = none := congrArg Quic.DerIntGet.Result.magnitude (Option.some.inj outcome).symm
      simp [empty] at scalar)
    have through : ByteFrame (PublicationWrites p) g.cpu.mem first.mem :=
      (inputStack.mono (fun _ => Or.inl)).trans firstFrame
    have upToMark : ByteFrame (PublicationWrites p) g.cpu.mem marked.mem := by rw [fullSame]; exact through
    have finalFrame := upToMark.trans (pubFrame.mono
      (Q := PublicationWrites p) (fun _ a => Or.inr (Or.inl a)))
    let tail := nextGateTrace p ++ rejectMarkerTrace p ++ publicationTrace p
    have runTail : WrapperRun (os := os) l tail first t :=
      wrapperRunOfSites h (append (append gate marker) publish)
        (appendSites (appendSites (nextGateSites p) (rejectMarkerSites p)) (publicationSites p))
    have path : acceptedTrace p = firstCallTrace p ++ firstIntegerTrace p ++ tail := by
      simp only [acceptedTrace, nextVal, if_true, tail, List.append_assoc]
    have executed : Executes l.actualEntry (integerActual l) (acceptedTrace p) g.cpu t := by
      rw [path]
      exact append (append before.1 firstRun) runTail.1
    have mapped : MappedCalls (os := os) l g (acceptedTrace p) {g with cpu := t} :=
      Or.inr (Or.inl ⟨firstCallTrace p, firstIntegerTrace p, tail, u, first, path, before, firstMapped, runTail⟩)
    exact ⟨t, executed, result, finalFrame, mapped, firstABI.trans (gateABI.trans (markerABI.trans pubABI))⟩
  · have pos : 0 < next := Nat.pos_of_ne_zero zero
    obtain ⟨r, firstRef, rValue⟩ := hasR pos
    have nextVal : integerNext p 2 = next := by simp [integerNext, firstRef, next]
    obtain ⟨v, last, between, secondMapped, secondRun, lastPC, lastLive, lastSP, secondABI,
      lastOutput, lastWrites, stackOnly, lastScope, lastArgs⟩ :=
      executeSecond h registration enough.2 firstPC firstLive firstSP firstScope firstArgs zero
    let finish := (last.mem.readSize .q (address (frameAddress p) 32)).toNat
    obtain ⟨_, noS, hasS⟩ := integerPublication captured pos nextBound bounded.2 lastOutput
    change (finish = 0 → _) at noS
    change 0 < finish → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 = some ⟨finish, some scalar⟩ ∧
      slice last.mem.read (address p.signature 32) 32 = scalar at hasS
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
    obtain ⟨marked, markRun, markPC, mark, same, markSP, markLive, markABI⟩ :=
      finishMarker h lastPC lastLive lastSP lastArgs.count lastScope
    have stable : ByteFrame (LocalWrites p g.extents) g.cpu.mem marked.mem := same.symm ▸ lastScope
    have foundPointer : marked.mem.readSize .q (address (frameAddress p) 48) = p.found := by
      rw [same]
      exact lastArgs.saved.found
    obtain ⟨t, tailRun, pc, sp, active, tailABI, status, found, publishFrame⟩ :=
      publishReturn h markPC markLive markSP foundPointer enough.1 stable
    have rSome : (read p.bytes).r = some r := by
      rw [formulaTwo]
      cases outcome : (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 with
      | none => rfl
      | some out => cases out with | mk endAt scalar => cases scalar <;> rfl
    have preservedFirst := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inl rfl)
      (stackOnly.mono (fun _ => Or.inl))
    have preservedPublication := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inl rfl)
      (publishFrame.mono (fun _ => Or.inr))
    rw [address_zero] at rValue preservedFirst preservedPublication
    have firstSlice : slice t.mem.read p.signature 32 = r := by
      rw [preservedPublication, same, secondKeepsFirst h.geometry enough.2 lastWrites,
        preservedFirst, rValue]
    have foundValue : t.mem.readSize .q p.found = if (read p.bytes).found then 1 else 0 := by
      rw [found, mark]
      change (if decide (finish = p.count) then 1 else 0) = _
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
        slice t.mem.read (address p.signature 32) 32 = s := by
      by_cases empty : finish = 0
      · rw [formulaTwo, noS empty] at wanted
        change (none : Option (List UInt8)) = some s at wanted
        cases wanted
      · obtain ⟨scalar, outcome, value⟩ := hasS (Nat.pos_of_ne_zero empty)
        rw [formulaTwo, outcome] at wanted
        have eq : scalar = s := Option.some.inj wanted
        have preserved := scalarSliceOfFrame h.geometry enough.1 enough.2 (Or.inr rfl)
          (publishFrame.mono (fun _ => Or.inr))
        rw [preserved, same, value, eq]
    have result : PublishedResult p t :=
      ⟨pc, sp, active, status, foundValue, fun _ eq => Option.some.inj (rSome.symm.trans eq) ▸ firstSlice,
        secondSlice⟩
    have frameFirst : ByteFrame (PublicationWrites p) u.mem first.mem := exactScalarFrame h.geometry (slot := 0) (Or.inl rfl) firstWrites (by
      intro _ _ _
      rw [if_pos rfl, rSome]
      rfl)
    have frameLast : ByteFrame (PublicationWrites p) v.mem last.mem := exactScalarFrame h.geometry (slot := 32) (Or.inr rfl) lastWrites (by
      rintro ⟨endAt, magnitude⟩ outcome magn
      cases magnitude with
      | none => exact False.elim (Bool.noConfusion magn)
      | some scalar =>
        rw [if_neg (by decide : 32 ≠ 0), formulaTwo, outcome]
        rfl)
    have upToFirst : ByteFrame (PublicationWrites p) g.cpu.mem first.mem :=
      (inputStack.mono (fun _ => Or.inl)).trans frameFirst
    have upToLast := (upToFirst.trans (stackOnly.mono (fun _ => Or.inl))).trans frameLast
    have upToMark : ByteFrame (PublicationWrites p) g.cpu.mem marked.mem := by rw [same]; exact upToLast
    have finalFrame := upToMark.trans (publishFrame.mono
      (Q := PublicationWrites p) (fun _ a => Or.inr (Or.inl a)))
    let tail := finishTrace p (decide (finish = p.count)) ++ publicationTrace p
    have endWrapper : WrapperRun (os := os) l tail last t :=
      wrapperRunOfSites h (append markRun tailRun)
        (appendSites (finishSites p _) (publicationSites p))
    have shape : acceptedTrace p =
        firstCallTrace p ++ firstIntegerTrace p ++ secondCallTrace p ++ secondIntegerTrace p next ++ tail := by
      simp only [acceptedTrace, nextVal, if_neg zero, lastVal, tail, List.append_assoc]
    have run : Executes l.actualEntry (integerActual l) (acceptedTrace p) g.cpu t := by
      rw [shape]
      exact append (append (append (append before.1 firstRun) between.1) secondRun) endWrapper.1
    have mapped : MappedCalls (os := os) l g (acceptedTrace p) {g with cpu := t} :=
      Or.inr (Or.inr ⟨firstCallTrace p, firstIntegerTrace p, secondCallTrace p, secondIntegerTrace p next,
        tail, u, first, v, last, shape, before, firstMapped, between, secondMapped, endWrapper⟩)
    exact ⟨t, run, result, finalFrame, mapped, firstABI.trans (secondABI.trans (markABI.trans tailABI))⟩

end Quic.DerSigGet.X86_64
