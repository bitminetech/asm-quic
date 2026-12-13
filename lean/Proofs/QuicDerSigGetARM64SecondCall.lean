import Proofs.QuicDerSigGetARM64Resume

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address region)
open Quic.DerIntGet.ARM64 (ByteFrame r64 readWordWrite)
open Quic.Put24.Contract (Load)

def nextTrace (p : Public) : List Access :=
  [⟨address p.entry 120, some (address (p.sp - 80) 48, 8), none⟩,
   ⟨address p.entry 124, none, none⟩]

structure NextReady (p : Public) (s t : State) (next : Address) : Prop where
  sp : t.sp = p.sp - 80
  mem : t.mem = s.mem
  live : t.status = .Running
  offset : r64 t .x9 = next
  unchanged : ∀ j : BitVec 5, j ≠ 9 → t.regs.read j = s.regs.read j

theorem nextGate {os : OS} {l : Load os.profile} {g : Invocation} {s : State}
    (h : Loaded os l g) (pc : s.pc = address l.actualEntry 120)
    (sp : s.sp = g.state.sp - 80) (live : s.status = .Running)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem)
    (grant : s.mem.canRead (address s.sp 48) 8 = true) :
    let p := key (os := os) l g.state
    let next := s.mem.read64 (address s.sp 48)
    ∃ t, StableExecutes l.actualEntry (integerActual l) (nextTrace p) s t ∧
      NextReady p s t next ∧ t.pc = address p.entry (if next = 0 then 188 else 128) := by
  let p := key (os := os) l g.state
  let b := l.actualEntry
  let a := scalar b s 30
  let t := scalar b a 31
  let next := s.mem.read64 (address s.sp 48)
  have img := wrapperImageOfFrame h frame
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [sp]
    exact frameBaseAligned h.stackAligned
  have one := step (integer := integerActual l) img ⟨30, by decide⟩ pc
    (show allowed s 30 from ⟨aligned, grant⟩) live
  have two := step (integer := integerActual l) (s := a) img ⟨31, by decide⟩ (by rfl) trivial live
  have run := appendStable one two
  have trace : [observe (instructions[30]'(by decide)) s, observe (instructions[31]'(by decide)) a] =
      nextTrace p := by
    simp only [nextTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address b 120) (some (address s.sp 48, 8)) none,
      Access.mk (address b 124) none none] = _
    rw [sp]
    rfl
  have route : t = if next = 0 then a.setPC (address b 188) else a.setPC (address b 128) := by
    rfl
  refine ⟨t, trace ▸ run, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [route]
    split <;> exact sp
  · rw [route]
    split <;> rfl
  · rw [route]
    split <;> exact live
  · rw [route]
    split <;> rfl
  · intro j other
    have diff : j ≠ 9#5 := other
    rw [route]
    split <;> simp [a, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, diff]
  · rw [route]
    split <;> rfl

def secondSetupTrace (p : Public) : List Access :=
  let f := p.sp - 80
  [⟨address p.entry 128, none, some (address f 24, 8)⟩,
   ⟨address p.entry 132, some (address f 56, 8), none⟩,
   ⟨address p.entry 136, none, none⟩, ⟨address p.entry 140, none, none⟩,
   ⟨address p.entry 144, some (address f 72, 8), none⟩,
   ⟨address p.entry 148, none, none⟩]

structure SecondInputs (p : Public) (s : State) : Prop where
  count : (s.mem.read64 (address s.sp 16)).toNat = p.count
  nextCapacity : (s.mem.read64 (address s.sp 32)).toNat = 8
  magnitudeCapacity : (s.mem.read64 (address s.sp 40)).toNat = 32
  input : s.mem.read64 (address s.sp 56) = p.input
  signature : s.mem.read64 (address s.sp 72) = p.signature
  readable : ∀ j < 10, j ≠ 6 → s.mem.canRead (address s.sp (8*j)) 8 = true

theorem prepareSecond {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s previous : State} {next : Address}
    (ready : NextReady (key (os := os) l g.state) previous s next)
    (pc : s.pc = address l.actualEntry 128)
    (args : SecondInputs (key (os := os) l g.state) s)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (secondSetupTrace p) s t ∧
      Prepared p t next.toNat 32 ∧ t.pc = address p.entry 152 ∧ t.status = .Running ∧
      ByteFrame (LocalWrites p g.extents) g.state.mem t.mem ∧
      ByteFrame p.stackWritable.Contains s.mem t.mem ∧
      t.mem = s.mem.write64 (address s.sp 24) next := by
  let p := key (os := os) l g.state
  let base := l.actualEntry
  let f := s.sp
  let a := scalar base s 32
  let b := scalar base a 33
  let c := scalar base b 34
  let d := scalar base c 35
  let e := scalar base d 36
  let t := scalar base e 37
  let m := s.mem.write64 (address f 24) next
  have memA : a.mem = m := by
    change s.mem.write64 (address s.sp 24) (r64 s .x9) = m
    rw [ready.offset]
  have memT : t.mem = m := memA
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : p.stackWritable.Valid := by
    simpa [Public.stack, Public.stackWritable, size] using
      h.geometry.valid (p.stack os.profile) (by simp [p])
  have stores : ByteFrame p.stackWritable.Contains s.mem m := by
    change ByteFrame _ s.mem (s.mem.write64 (address s.sp 24) next)
    rw [ready.sp]
    exact stackWrite valid (offset := 24) (by decide) s.mem next
  have after : ByteFrame (LocalWrites p g.extents) g.state.mem m :=
    frame.trans (stores.mono (fun _ => Or.inl))
  have validStack : (region f 80).Valid := by
    change (region s.sp 80).Valid
    rw [ready.sp]
    exact valid
  have img := wrapperImageOfFrame h frame
  have afterImg : HasImage base a.mem := wrapperImageOfFrame h (memA.symm ▸ after)
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [ready.sp]
    exact frameBaseAligned h.stackAligned
  have w : s.mem.canWrite (address s.sp 24) 8 = true := by
    rw [ready.sp, frame.canWrite]
    exact (h.stackWord 3 (by decide)).2
  have r56 : a.mem.canRead (address s.sp 56) 8 = true := by
    rw [memA]
    apply writeWordReadable
    exact args.readable 7 (by decide) (by decide)
  have r72 : a.mem.canRead (address s.sp 72) 8 = true := by
    rw [memA]
    apply writeWordReadable
    exact args.readable 9 (by decide) (by decide)
  have one := step (integer := integerActual l) img ⟨32, by decide⟩ pc
    (show allowed s 32 from ⟨aligned, w⟩) ready.live
  have two := step (integer := integerActual l) (s := a) afterImg ⟨33, by decide⟩ (by rfl)
    (show allowed a 33 from ⟨aligned, r56⟩) ready.live
  have three := step (integer := integerActual l) (s := b) afterImg ⟨34, by decide⟩ (by rfl) trivial ready.live
  have four := step (integer := integerActual l) (s := c) afterImg ⟨35, by decide⟩ (by rfl) trivial ready.live
  have five := step (integer := integerActual l) (s := d) afterImg ⟨36, by decide⟩ (by rfl)
    (show allowed d 36 from ⟨aligned, r72⟩) ready.live
  have six := step (integer := integerActual l) (s := e) afterImg ⟨37, by decide⟩ (by rfl) trivial ready.live
  have run := appendStable one (appendStable two (appendStable three (appendStable four (appendStable five six))))
  have trace : [observe (instructions[32]'(by decide)) s, observe (instructions[33]'(by decide)) a,
      observe (instructions[34]'(by decide)) b, observe (instructions[35]'(by decide)) c,
      observe (instructions[36]'(by decide)) d, observe (instructions[37]'(by decide)) e] =
        secondSetupTrace p := by
    simp only [secondSetupTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address base 128) none (some (address s.sp 24, 8)),
      Access.mk (address base 132) (some (address s.sp 56, 8)) none,
      Access.mk (address base 136) none none, Access.mk (address base 140) none none,
      Access.mk (address base 144) (some (address s.sp 72, 8)) none,
      Access.mk (address base 148) none none] = _
    rw [ready.sp]
    rfl
  have other (j : Nat) (apart : 24 + 8 ≤ j ∨ j + 8 ≤ 24) (fits : j + 8 ≤ 80) :
      m.read64 (address s.sp j) = s.mem.read64 (address s.sp j) :=
    frameWordOther f s.mem next 24 j apart (by decide) fits validStack
  refine ⟨t, trace ▸ run, ⟨?_, ready.sp, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, ready.live, memT.symm ▸ after, memT.symm ▸ stores, memT⟩
  · have same : r64 t .x0 = r64 b .x0 := rfl
    change r64 t .x0 = p.input
    rw [same]
    change a.mem.read64 (address s.sp 56) = p.input
    rw [memA]
    rw [other 56 (by decide) (by decide)]
    exact args.input
  · have same : r64 t .x3 = address (r64 e .x3) 32 := rfl
    change r64 t .x3 = address p.signature 32
    rw [same]
    change address (d.mem.read64 (address s.sp 72)) 32 = address p.signature 32
    have memD : d.mem = a.mem := rfl
    rw [memD, memA]
    rw [other 72 (by decide) (by decide), args.signature]
  · change (t.mem.read64 (address s.sp 16)).toNat = p.count
    rw [memT, other 16 (by decide) (by decide)]
    exact args.count
  · change (t.mem.read64 (address s.sp 24)).toNat = next.toNat
    rw [memT]
    unfold m f
    rw [readWordWrite]
  · change (t.mem.read64 (address s.sp 32)).toNat = 8
    rw [memT, other 32 (by decide) (by decide)]
    exact args.nextCapacity
  · change (t.mem.read64 (address s.sp 40)).toNat = 32
    rw [memT, other 40 (by decide) (by decide)]
    exact args.magnitudeCapacity
  · intro j hj
    change t.mem.canRead (address s.sp (16 + 8*j)) 8 = true
    rw [memT]
    apply writeWordReadable
    rw [show 16 + 8*j = 8*(2+j) by omega]
    exact args.readable (2+j) (by omega) (by omega)

theorem executeSecond {os : OS} {l : Load os.profile} {g : Invocation} {s previous : State}
    {next : Address} (h : Loaded os l g)
    (registered : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile ∧
      address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (ready : NextReady (key (os := os) l g.state) previous s next)
    (pc : s.pc = address l.actualEntry 128)
    (args : SecondInputs (key (os := os) l g.state) s)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ (inner : Load os.profile) (start entry finish : State) (es : List Access),
      Nested l inner 152 ∧
      StableExecutes l.actualEntry (integerActual l) (secondSetupTrace p) s start ∧
      StableExecutes l.actualEntry (integerActual l) [⟨address p.entry 152, none, none⟩] start entry ∧
      IntegerRun (os := os) l g.extents.input 152 es entry finish ∧
      StableExecutes l.actualEntry (integerActual l) es entry finish ∧
      finish.pc = address p.entry 156 ∧ finish.status = .Running ∧
      Quic.DerIntGet.ARM64.Frame entry finish ∧ finish.sp = start.sp ∧
      Prepared p start next.toNat 32 ∧
      ByteFrame (LocalWrites p g.extents) g.state.mem start.mem ∧
      ByteFrame p.stackWritable.Contains s.mem start.mem ∧
      start.mem = s.mem.write64 (address s.sp 24) next ∧
      let int := integerPublic p (address p.entry 156) next.toNat 32
      es = Quic.DerIntGet.ARM64.traceArm int ∧
      finish.mem = Quic.DerIntGet.ARM64.finalMem int start.mem ∧
      ByteFrame (fun a => (region int.next 8).Contains a ∨ (region int.magnitude 32).Contains a)
        start.mem finish.mem ∧ IntegerOutput int finish := by
  let p := key (os := os) l g.state
  have valid := h.geometry.valid (region p.entry imageARM64.length) (by simp [p])
  obtain ⟨inner, link⟩ := nestedLoad h.linked
    (site := 152) (by cases os <;> decide) (by decide : 152 < imageARM64.length) valid
  have identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile :=
    ⟨link.1.trans registered.1,
      (link.2.2.1.trans (congrArg (fun a => address a 152) h.linked.1)).symm ▸ registered.2⟩
  obtain ⟨start, setup, prep, atCall, live, safe, frameStack, writes⟩ := prepareSecond h ready pc args frame
  obtain ⟨entry, finish, es, bl, mapped, run, ret, running, abi, sp, integerTrace, _, outputs, footprint, published⟩ :=
    runPreparedCall h link identity (Or.inr rfl) (Or.inr rfl) enough prep atCall live safe
  rw [atCall] at bl
  have returnPC : Quic.DerIntGet.callReturn inner = address p.entry 156 := by
    rw [Quic.DerIntGet.callReturn, link.2.2.2.2, Quic.DerIntGet.address_add]
    cases os <;> rfl
  rw [returnPC] at integerTrace outputs footprint published
  exact ⟨inner, start, entry, finish, es, link, setup, bl, mapped, run, ret.trans returnPC, running, abi,
    sp, prep, safe, frameStack, writes, integerTrace, outputs, footprint, published⟩

theorem recoverSecondInputs {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s t : State} {start : Nat} {ret : Address}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (prep : Prepared (key (os := os) l g.state) s start 0)
    (saved : SavedWords g.state (key (os := os) l g.state) s)
    (sp : t.sp = s.sp)
    (final : t.mem = Quic.DerIntGet.ARM64.finalMem
      (integerPublic (key (os := os) l g.state) ret start 0) s.mem)
    (footprint : let q := integerPublic (key (os := os) l g.state) ret start 0
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a)
        s.mem t.mem) :
    SecondInputs (key (os := os) l g.state) t ∧
      t.mem.canRead (address t.sp 48) 8 = true := by
  let p := key (os := os) l g.state
  have word (off : Nat) (fits : off + 8 ≤ 80) (beside : off + 8 ≤ 48 ∨ 56 ≤ off) :
      t.mem.read64 (address t.sp off) = s.mem.read64 (address s.sp off) := by
    rw [sp]
    apply footprint.read64
    intro i hi
    rw [prep.stack]
    exact integerAvoidsStackWord h (start := start) (ret := ret) enough (Or.inl rfl) off i fits beside hi
  have read (j : Nat) (hj : j < 10) : t.mem.canRead (address t.sp (8*j)) 8 = true := by
    rw [sp, final]
    exact integerFinalReadable _ _ _ _ (saved.readable j hj)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun j hj _ => read j hj⟩, read 6 (by decide)⟩
  · rw [word 16 (by decide) (by decide)]
    exact prep.count
  · rw [word 32 (by decide) (by decide)]
    exact prep.nextCapacity
  · rw [word 40 (by decide) (by decide)]
    exact prep.magnitudeCapacity
  · rw [word 56 (by decide) (by decide)]
    exact saved.input
  · rw [word 72 (by decide) (by decide)]
    exact saved.signature

theorem executeIntegerPaths {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registeredEntry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile)
    (firstRegistered : address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (secondRegistered : address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (enoughFound : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (enoughScalar : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (bounded : 8 ≤ (key (os := os) l g.state).count ∧ (key (os := os) l g.state).count ≤ 72)
    (passes : sequencePassed (key (os := os) l g.state)) :
    let p := key (os := os) l g.state
    ∃ (entry finish after : State) (firstTrace : List Access),
      StableExecutes l.actualEntry (integerActual l)
        (headerTrace p ++ firstSetupTrace p ++ [⟨address p.entry 116, none, none⟩]) g.state entry ∧
      IntegerRun (os := os) l g.extents.input 116 firstTrace entry finish ∧
      StableExecutes l.actualEntry (integerActual l) firstTrace entry finish ∧
      StableExecutes l.actualEntry (integerActual l) (nextTrace p) finish after ∧
      let next := finish.mem.read64 (address finish.sp 48)
      (next = 0 ∧ after.pc = address p.entry 188) ∨
        (next ≠ 0 ∧ ∃ (secondEntry secondFinish : State) (secondTrace : List Access),
          StableExecutes l.actualEntry (integerActual l)
            (secondSetupTrace p ++ [⟨address p.entry 152, none, none⟩]) after secondEntry ∧
          IntegerRun (os := os) l g.extents.input 152 secondTrace secondEntry secondFinish ∧
          StableExecutes l.actualEntry (integerActual l) secondTrace secondEntry secondFinish ∧
          secondFinish.pc = address p.entry 156 ∧ secondFinish.status = .Running) := by
  let p := key (os := os) l g.state
  obtain ⟨_, start, entry, finish, es, _, setup, bl, first, run, pc, live, _, sp, prep, saved,
    localFrame, _, _, outputs, footprint, _⟩ :=
    executeFirst h ⟨registeredEntry, firstRegistered⟩ enoughFound enoughScalar bounded passes
  obtain ⟨args, grant⟩ := recoverSecondInputs h enoughScalar prep saved sp outputs footprint
  have safe := integerPostFrame h enoughScalar (Or.inl rfl)
    (localFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl)) footprint
  obtain ⟨after, advance, ready, route⟩ := nextGate h pc (sp.trans prep.stack) live safe grant
  let next := finish.mem.read64 (address finish.sp 48)
  refine ⟨entry, finish, after, es, appendStable setup bl, first, run, advance, ?_⟩
  change after.pc = address p.entry (if next = 0 then 188 else 128) at route
  change (_ ∧ _) ∨ (_ ∧ _)
  by_cases zero : next = 0
  · exact Or.inl ⟨zero, by simpa only [if_pos zero] using route⟩
  · have pcAfter : after.pc = address p.entry 128 := by simpa only [if_neg zero] using route
    have argsAfter : SecondInputs p after := by
      have esp : after.sp = finish.sp := ready.sp.trans (sp.trans prep.stack).symm
      exact ⟨by rw [ready.mem, esp]; exact args.count,
        by rw [ready.mem, esp]; exact args.nextCapacity,
        by rw [ready.mem, esp]; exact args.magnitudeCapacity,
        by rw [ready.mem, esp]; exact args.input,
        by rw [ready.mem, esp]; exact args.signature,
        by intro j hj apart; rw [ready.mem, esp]; exact args.readable j hj apart⟩
    obtain ⟨_, _, secondEntry, secondExit, secondTrace, _, setup, bl, checked, runTwo, ret, live, _⟩ :=
      executeSecond h ⟨registeredEntry, secondRegistered⟩ enoughScalar ready pcAfter argsAfter
        (ready.mem.symm ▸ safe)
    exact Or.inr ⟨zero, secondEntry, secondExit, secondTrace, appendStable setup bl, checked, runTwo, ret, live⟩

end Quic.DerSigGet.ARM64
