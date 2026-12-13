import Proofs.QuicDerSigGetARM64Sequence

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero region)
open Quic.DerIntGet.ARM64 (ByteFrame r64 readWordWrite)
open Quic.Put24.Contract (Load)

def firstSetupTrace (p : Public) : List Access :=
  let f := p.sp - 80
  [⟨address p.entry 88, none, none⟩, ⟨address p.entry 92, none, some (address f 16, 16)⟩,
   ⟨address p.entry 96, none, none⟩, ⟨address p.entry 100, none, none⟩,
   ⟨address p.entry 104, none, some (address f 32, 16)⟩,
   ⟨address p.entry 108, none, none⟩, ⟨address p.entry 112, none, none⟩]

theorem savedWordAt {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (i : Nat) (fits : i + 8 ≤ 56) :
    let f := g.state.sp - 80
    (savedArgs g.state).read64 (address f i) = (savedFrame g.state).read64 (address f i) := by
  let p := key (os := os) l g.state
  let f := g.state.sp - 80
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : (region f 80).Valid := by
    simpa [f, Public.stack, size] using h.geometry.valid (p.stack os.profile) (by simp [p])
  change ((((savedFrame g.state).write64 (address f 56) (r64 g.state .x0)).write64
    (address f 64) (r64 g.state .x2)).write64 (address f 72) (r64 g.state .x3)).read64
      (address f i) = _
  rw [frameWordOther f _ _ 72 i (Or.inr (by omega)) (by decide) (by omega) valid,
    frameWordOther f _ _ 64 i (Or.inr (by omega)) (by decide) (by omega) valid,
    frameWordOther f _ _ 56 i (Or.inr (by omega)) (by decide) (by omega) valid]

structure SavedWords (initial : State) (p : Public) (s : State) : Prop where
  fp : s.mem.read64 s.sp = r64 initial (.gpr 29)
  lr : s.mem.read64 (address s.sp 8) = r64 initial .lr
  input : s.mem.read64 (address s.sp 56) = p.input
  found : s.mem.read64 (address s.sp 64) = p.found
  signature : s.mem.read64 (address s.sp 72) = p.signature
  readable : ∀ j < 10, s.mem.canRead (address s.sp (8*j)) 8 = true

theorem prepareFirst {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (ready : HeaderReady g.state s (key (os := os) l g.state))
    (pc : s.pc = address l.actualEntry 88)
    (frame : ByteFrame (key (os := os) l g.state).stackWritable.Contains g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (firstSetupTrace p) s t ∧
      Prepared p t 2 0 ∧ SavedWords g.state p t ∧ t.pc = address p.entry 116 ∧ t.status = .Running ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.mem := by
  let p := key (os := os) l g.state
  let base := l.actualEntry
  let f := p.sp - 80
  let a := scalar base s 22
  let b := scalar base a 23
  let c := scalar base b 24
  let d := scalar base c 25
  let e := scalar base d 26
  let v := scalar base e 27
  let t := scalar base v 28
  let count := r64 s .x9
  let m1 := s.mem.write64 (address f 16) count
  let m2 := m1.write64 (address f 24) 2
  let m3 := m2.write64 (address f 32) 8
  let m4 := m3.write64 (address f 40) 32
  have len : os.profile.stack = 0 := by cases os <;> rfl
  have valid : p.stackWritable.Valid := by
    simpa [Public.stack, Public.stackWritable, len] using
      h.geometry.valid (p.stack os.profile) (by simp [p])
  have fr1 : ByteFrame p.stackWritable.Contains g.state.mem m1 :=
    frame.trans (stackWrite valid (offset := 16) (by decide) s.mem count)
  have fr2 : ByteFrame p.stackWritable.Contains g.state.mem m2 :=
    fr1.trans (stackWrite valid (offset := 24) (by decide) m1 2)
  have fr3 : ByteFrame p.stackWritable.Contains g.state.mem m3 :=
    fr2.trans (stackWrite valid (offset := 32) (by decide) m2 8)
  have fr4 : ByteFrame p.stackWritable.Contains g.state.mem m4 :=
    fr3.trans (stackWrite valid (offset := 40) (by decide) m3 32)
  have memB : b.mem = m2 := by
    change (s.mem.write64 (address s.sp 16) count).write64 (address s.sp 24) 2 = m2
    rw [ready.sp]
    rfl
  have memT : t.mem = m4 := by
    change (b.mem.write64 (address s.sp 32) 8).write64 (address s.sp 40) 32 = m4
    rw [memB, ready.sp]
    rfl
  have img {m : Memory} (scope : ByteFrame p.stackWritable.Contains g.state.mem m) :=
    wrapperImageOfFrame h (scope.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have ib : HasImage base b.mem := img (memB.symm ▸ fr2)
  have ie : HasImage base e.mem := img (memT.symm ▸ fr4)
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [ready.sp]
    exact frameBaseAligned h.stackAligned
  have w {m : Memory} (scope : ByteFrame p.stackWritable.Contains g.state.mem m)
      (i : Nat) (small : i < 10) : m.canWrite (address s.sp (8*i)) 8 = true := by
    rw [ready.sp, scope.canWrite]
    exact (h.stackWord i small).2
  have one := step (integer := integerActual l) (img frame) ⟨22, by decide⟩ pc trivial ready.live
  have two := step (integer := integerActual l) (s := a) (img frame) ⟨23, by decide⟩ (by rfl)
    (show allowed a 23 from ⟨aligned, w frame 2 (by decide), w frame 3 (by decide)⟩) ready.live
  have three := step (integer := integerActual l) (s := b) ib ⟨24, by decide⟩ (by rfl) trivial ready.live
  have four := step (integer := integerActual l) (s := c) ib ⟨25, by decide⟩ (by rfl) trivial ready.live
  have five := step (integer := integerActual l) (s := d) ib ⟨26, by decide⟩ (by rfl)
    (show allowed d 26 from ⟨aligned, w (memB.symm ▸ fr2) 4 (by decide),
      w (memB.symm ▸ fr2) 5 (by decide)⟩) ready.live
  have six := step (integer := integerActual l) (s := e) ie ⟨27, by decide⟩ (by rfl) trivial ready.live
  have seven := step (integer := integerActual l) (s := v) ie ⟨28, by decide⟩ (by rfl) trivial ready.live
  have run := appendStable one (appendStable two (appendStable three (appendStable four (appendStable five (appendStable six seven)))))
  have trace : [observe (instructions[22]'(by decide)) s, observe (instructions[23]'(by decide)) a,
      observe (instructions[24]'(by decide)) b, observe (instructions[25]'(by decide)) c,
      observe (instructions[26]'(by decide)) d, observe (instructions[27]'(by decide)) e,
      observe (instructions[28]'(by decide)) v] = firstSetupTrace p := by
    simp only [firstSetupTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address base 88) none none, Access.mk (address base 92) none (some (address s.sp 16, 16)),
      Access.mk (address base 96) none none, Access.mk (address base 100) none none,
      Access.mk (address base 104) none (some (address s.sp 32, 16)),
      Access.mk (address base 108) none none, Access.mk (address base 112) none none] = _
    rw [ready.sp]
    rfl
  change StableExecutes base (integerActual l) _ s t at run
  have readStack (j : Nat) (hj : j < 10) : t.mem.canRead (address t.sp (8*j)) 8 = true := by
    change t.mem.canRead (address s.sp (8*j)) 8 = true
    rw [memT, ready.sp]
    unfold m4 m3 m2 m1
    repeat apply writeWordReadable
    rw [ready.mem]
    exact savedArgsReadable _ (h.stackWord j hj).1
  have saved (j : Nat) (outside : j+8 ≤ 16 ∨ 48 ≤ j) (fits : j + 8 ≤ 80) :
      t.mem.read64 (address t.sp j) = (savedArgs g.state).read64 (address f j) := by
    change t.mem.read64 (address s.sp j) = _
    rw [memT, ready.sp]
    change m4.read64 (address f j) = _
    unfold m4 m3 m2 m1
    rw [frameWordOther f _ _ 40 j (by omega) (by decide) fits valid,
      frameWordOther f _ _ 32 j (by omega) (by decide) fits valid,
      frameWordOther f _ _ 24 j (by omega) (by decide) fits valid,
      frameWordOther f _ _ 16 j (by omega) (by decide) fits valid, ready.mem]
  refine ⟨t, ?_, ⟨?_, ready.sp, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, readStack⟩, rfl, ready.live, memT.symm ▸ fr4⟩
  · exact trace ▸ run
  · exact ready.unchanged 0 (by decide) (by decide) (by decide) (by decide)
  · rw [address_zero]
    exact ready.unchanged 3 (by decide) (by decide) (by decide) (by decide)
  · have same : m4.read64 (address f 16) = count := by
      unfold m4 m3 m2 m1
      rw [frameWordOther f _ _ 40 16 (by decide) (by decide) (by decide) valid,
        frameWordOther f _ _ 32 16 (by decide) (by decide) (by decide) valid,
        frameWordOther f _ _ 24 16 (by decide) (by decide) (by decide) valid, readWordWrite]
    change (t.mem.read64 (address s.sp 16)).toNat = _
    rw [memT, ready.sp]
    change (m4.read64 (address f 16)).toNat = p.count
    rw [same]
    exact ready.count
  · change (t.mem.read64 (address s.sp 24)).toNat = _
    rw [memT, ready.sp]
    change (m4.read64 (address f 24)).toNat = 2
    unfold m4 m3 m2
    rw [frameWordOther f _ _ 40 24 (by decide) (by decide) (by decide) valid,
      frameWordOther f _ _ 32 24 (by decide) (by decide) (by decide) valid, readWordWrite]
    rfl
  · change (t.mem.read64 (address s.sp 32)).toNat = _
    rw [memT, ready.sp]
    change (m4.read64 (address f 32)).toNat = 8
    unfold m4 m3
    rw [frameWordOther f _ _ 40 32 (by decide) (by decide) (by decide) valid, readWordWrite]
    rfl
  · change (t.mem.read64 (address s.sp 40)).toNat = _
    rw [memT, ready.sp]
    change (m4.read64 (address f 40)).toNat = 32
    unfold m4
    rw [readWordWrite]
    rfl
  · intro j hj
    rw [show 16 + 8*j = 8*(2+j) by omega]
    exact readStack (2+j) (by omega)
  · have word0 : (savedArgs g.state).read64 (address f 0) =
        (savedFrame g.state).read64 (address f 0) := savedWordAt h 0 (by decide)
    change t.mem.read64 s.sp = _
    rw [← address_zero s.sp]
    change t.mem.read64 (address t.sp 0) = _
    rw [saved 0 (by decide) (by decide), word0]
    change ((g.state.mem.write64 (address f 0) (r64 g.state (.gpr 29))).write64
      (address f 8) (r64 g.state .lr)).read64 (address f 0) = _
    rw [frameWordOther f _ _ 8 0 (by decide) (by decide) (by decide) valid, readWordWrite]
  · have word8 : (savedArgs g.state).read64 (address f 8) =
        (savedFrame g.state).read64 (address f 8) := savedWordAt h 8 (by decide)
    rw [saved 8 (by decide) (by decide), word8]
    exact readWordWrite _ _ _
  · rw [saved 56 (by decide) (by decide)]
    change (((savedFrame g.state).write64 (address f 56) p.input).write64
      (address f 64) p.found |>.write64 (address f 72) p.signature).read64 (address f 56) = _
    rw [frameWordOther f _ _ 72 56 (by decide) (by decide) (by decide) valid,
      frameWordOther f _ _ 64 56 (by decide) (by decide) (by decide) valid, readWordWrite]
  · rw [saved 64 (by decide) (by decide)]
    change (((savedFrame g.state).write64 (address f 56) p.input).write64
      (address f 64) p.found |>.write64 (address f 72) p.signature).read64 (address f 64) = _
    rw [frameWordOther f _ _ 72 64 (by decide) (by decide) (by decide) valid, readWordWrite]
  · rw [saved 72 (by decide) (by decide)]
    change ((savedFrame g.state).write64 (address f 56) p.input |>.write64
      (address f 64) p.found |>.write64 (address f 72) p.signature).read64 (address f 72) = _
    rw [readWordWrite]

theorem executeFirst {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registered : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile ∧
      address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (enoughFound : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (enoughScalar : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (bounded : 8 ≤ (key (os := os) l g.state).count ∧ (key (os := os) l g.state).count ≤ 72)
    (passes : sequencePassed (key (os := os) l g.state)) :
    let p := key (os := os) l g.state
    ∃ (inner : Load os.profile) (start entry finish : State) (es : List Access),
      Nested l inner 116 ∧
      StableExecutes l.actualEntry (integerActual l) (headerTrace p ++ firstSetupTrace p) g.state start ∧
      StableExecutes l.actualEntry (integerActual l) [⟨address p.entry 116, none, none⟩] start entry ∧
      IntegerRun (os := os) l g.extents.input 116 es entry finish ∧
      StableExecutes l.actualEntry (integerActual l) es entry finish ∧
      finish.pc = address p.entry 120 ∧ finish.status = .Running ∧
      Quic.DerIntGet.ARM64.Frame entry finish ∧ finish.sp = start.sp ∧
      Prepared p start 2 0 ∧ SavedWords g.state p start ∧ ByteFrame p.stackWritable.Contains g.state.mem start.mem ∧
      let int := integerPublic p (address p.entry 120) 2 0
      es = Quic.DerIntGet.ARM64.traceArm int ∧
      (finish.readReg64 .x0).toNat = (Quic.DerIntGet.plannedResult int).1 ∧
      finish.mem = Quic.DerIntGet.ARM64.finalMem int start.mem ∧
      ByteFrame (fun a => (region int.next 8).Contains a ∨ (region int.magnitude 32).Contains a)
        start.mem finish.mem ∧ IntegerOutput int finish := by
  let p := key (os := os) l g.state
  have valid := h.geometry.valid (Quic.DerIntGet.region p.entry imageARM64.length) (by simp [p])
  obtain ⟨inner, link⟩ := nestedLoad h.linked
    (site := 116) (by cases os <;> decide) (by decide : 116 < imageARM64.length) valid
  have identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile :=
    ⟨link.1.trans registered.1, (link.2.2.1.trans (congrArg (fun a => address a 116) h.linked.1)).symm ▸ registered.2⟩
  obtain ⟨u, headerRun, ready, frame, pc⟩ := validCapacityHeader h enoughFound enoughScalar
  have countOk : ¬(p.count < 8 ∨ 72 < p.count) :=
    fun failed => failed.elim (Nat.not_lt_of_ge bounded.1) (Nat.not_lt_of_ge bounded.2)
  change u.pc = address p.entry
    (if p.count < 8 ∨ 72 < p.count then 188 else if sequencePassed p then 88 else 188) at pc
  obtain ⟨start, setup, prepared, saved, atCall, live, safe⟩ := prepareFirst h ready
    (by have good : sequencePassed p := passes; simpa only [if_neg countOk, if_pos good] using pc) frame
  obtain ⟨entry, finish, es, bl, mapped, run, ret, running, abi, sp, integerTrace, status, outputs, footprint, published⟩ :=
    runPreparedCall h link identity (Or.inl rfl) (Or.inl rfl) enoughScalar prepared atCall live
      (safe.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  rw [atCall] at bl
  have returnPC : Quic.DerIntGet.callReturn inner = address p.entry 120 := by
    rw [Quic.DerIntGet.callReturn, link.2.2.2.2, Quic.DerIntGet.address_add]
    cases os <;> rfl
  rw [returnPC] at integerTrace status outputs footprint published
  exact ⟨inner, start, entry, finish, es, link, appendStable headerRun setup, bl, mapped, run,
    ret.trans returnPC, running, abi, sp, prepared, saved, safe, integerTrace, status, outputs, footprint, published⟩

end Quic.DerSigGet.ARM64
