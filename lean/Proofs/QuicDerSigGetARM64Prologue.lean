import Proofs.QuicDerSigGetARM64Memory

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add)
open Quic.DerIntGet.ARM64 (ByteFrame cc64 r64)
open Quic.Put24.Contract (Load)

def savedFrame (s : State) : Memory :=
  let f := s.sp - 80
  (s.mem.write64 (address f 0) (r64 s (.gpr 29))).write64 (address f 8) (r64 s .lr)

def stackTrace (p : Public) : List Access :=
  [⟨p.entry, none, some (p.sp - 80, 16)⟩, ⟨address p.entry 4, none, none⟩]

structure FrameReady (s t : State) : Prop where
  sp : t.sp = s.sp - 80
  mem : t.mem = savedFrame s
  live : t.status = s.status
  unchanged : ∀ i : BitVec 5, i ≠ 29 → t.regs.read i = s.regs.read i

theorem savePrologue {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (stackTrace p) g.state t ∧
      FrameReady g.state t ∧ t.pc = address p.entry 8 ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.mem := by
  let p := key (os := os) l g.state
  let s := g.state
  let b := l.actualEntry
  let f := s.sp - 80
  let s0 := scalar b s 0
  let s1 := scalar b s0 1
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have gStack : (p.stack os.profile).Valid := h.geometry.valid _ (by simp [p])
  have valid : p.stackWritable.Valid := by
    simpa [Public.stack, Public.stackWritable, stackSize] using gStack
  have wr0 := (h.stackWord 0 (by decide)).2
  have wr1 := (h.stackWord 1 (by decide)).2
  have grant : allowed s 0 := ⟨spAlignedOf s h.stackAligned, wr0, wr1⟩
  have m0 : ByteFrame p.stackWritable.Contains s.mem s0.mem := by
    have written : s0.mem = savedFrame s := rfl
    rw [written]
    have a := stackWrite valid (offset := 0) (by decide) s.mem (r64 s (.gpr 29))
    have c := stackWrite valid (offset := 8) (by decide) (s.mem.write64 (address f 0) (r64 s (.gpr 29))) (r64 s .lr)
    exact ByteFrame.trans (allowed := p.stackWritable.Contains) a c
  have stable : ByteFrame (LocalWrites p g.extents) g.state.mem s0.mem :=
    m0.mono (fun _ h => Or.inl h)
  have img := wrapperImageOfFrame h stable
  have first := step (integer := integerActual l) h.image ⟨0, by decide⟩ (by change s.pc = address b 0; rw [Quic.DerIntGet.address_zero]; exact h.pc) grant h.live
  have second := step (integer := integerActual l) img ⟨1, by decide⟩
    (show s0.pc = address b 4 by rfl) trivial (show s0.status = .Running from h.live)
  have hpc := h.pc
  have trace : [(observe (instructions[0]'(by decide)) s),
      (observe (instructions[1]'(by decide)) s0)] = stackTrace p := by
    simp only [stackTrace, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64]
    change s.pc = b at hpc
    rw [hpc]
    change [Access.mk b none (some (s.sp + (-80#64), 16)), Access.mk (address b 4) none none] =
      [Access.mk b none (some (s.sp - 80, 16)), Access.mk (address b 4) none none]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have run := appendStable first second
  change StableExecutes b (integerActual l) [observe (instructions[0]'(by decide)) s,
    observe (instructions[1]'(by decide)) s0] s s1 at run
  rw [trace] at run
  have mem1 : s1.mem = savedFrame s := rfl
  refine ⟨s1, run, ⟨rfl, mem1, rfl, ?_⟩, rfl, m0⟩
  intro i apart
  have different : i ≠ 29#5 := apart
  simp [s1, s0, scalar, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, different, s]

def capacityTrace (p : Public) : List Access :=
  [⟨address p.entry 8, some (address p.bounds 8, 8), none⟩,
    ⟨address p.entry 12, none, none⟩, ⟨address p.entry 16, none, none⟩] ++
  if p.foundCapacity < 8 then [] else
    [⟨address p.entry 20, some (address p.bounds 16, 8), none⟩,
      ⟨address p.entry 24, none, none⟩, ⟨address p.entry 28, none, none⟩]

def capacitySite (p : Public) : Nat :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then 45 else 8

theorem foundCheck {base integer : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = address base 8)
    (read : s.mem.canRead (address (r64 s .x1) 8) 8 = true) :
    ∃ t, StableExecutes base integer
      [⟨address base 8, some (address (r64 s .x1) 8, 8), none⟩,
        ⟨address base 12, none, none⟩, ⟨address base 16, none, none⟩] s t ∧
      t.pc = address base (if (s.mem.read64 (address (r64 s .x1) 8)).toNat < 8
        then 180 else 20) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ i : BitVec 5, i ≠ 9 → t.regs.read i = s.regs.read i := by
  let a := scalar base s 2
  let b := scalar base a 3
  let c := scalar base b 4
  have one := step (integer := integer) image ⟨2, by decide⟩ pc (show allowed s 2 from read) live
  have two := step (integer := integer) (s := a) image ⟨3, by decide⟩
    (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨4, by decide⟩
    (by rfl) trivial live
  have run := appendStable one (appendStable two three)
  change StableExecutes base integer
    [observe (instructions[2]'(by decide)) s, observe (instructions[3]'(by decide)) a,
      observe (instructions[4]'(by decide)) b] s c at run
  have events :
      [observe (instructions[2]'(by decide)) s, observe (instructions[3]'(by decide)) a,
        observe (instructions[4]'(by decide)) b] =
      [⟨address base 8, some (address (r64 s .x1) 8, 8), none⟩,
        ⟨address base 12, none, none⟩, ⟨address base 16, none, none⟩] := by
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, pc]
    rfl
  rw [events] at run
  have branch := cc64 (s.mem.read64 (address (r64 s .x1) 8)) (8#64)
  change ConditionHolds .CC b.pstate =
    decide ((s.mem.read64 (address (r64 s .x1) 8)).toNat < 8) at branch
  have target : c.pc = address base (if (s.mem.read64 (address (r64 s .x1) 8)).toNat < 8
      then 180 else 20) := by
    by_cases h : (s.mem.read64 (address (r64 s .x1) 8)).toNat < 8
    · have taken : ConditionHolds .CC b.pstate = true := by simpa only [h, decide_true] using branch
      simp [c, scalar, taken, h, State.setPC]
    · have fallthrough : ConditionHolds .CC b.pstate = false := by
        simpa only [h, decide_false] using branch
      simp [c, scalar, fallthrough, h, State.setPC]
  refine ⟨c, run, target, ?_, ?_, ?_, ?_⟩
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 20)).mem = s.mem
    split <;> rfl
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 20)).sp = s.sp
    split <;> rfl
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 20)).status = .Running
    split <;> exact live
  · intro i apart
    have distinct : i ≠ 9#5 := apart
    change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 20)).regs.read i = s.regs.read i
    split <;> simp [b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, distinct]

theorem signatureCheck {base integer : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = address base 20)
    (read : s.mem.canRead (address (r64 s .x1) 16) 8 = true) :
    ∃ t, StableExecutes base integer
      [⟨address base 20, some (address (r64 s .x1) 16, 8), none⟩,
        ⟨address base 24, none, none⟩, ⟨address base 28, none, none⟩] s t ∧
      t.pc = address base (if (s.mem.read64 (address (r64 s .x1) 16)).toNat < 64
        then 180 else 32) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ i : BitVec 5, i ≠ 9 → t.regs.read i = s.regs.read i := by
  let a := scalar base s 5
  let b := scalar base a 6
  let c := scalar base b 7
  have one := step (integer := integer) image ⟨5, by decide⟩ pc (show allowed s 5 from read) live
  have two := step (integer := integer) (s := a) image ⟨6, by decide⟩
    (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨7, by decide⟩
    (by rfl) trivial live
  have run := appendStable one (appendStable two three)
  change StableExecutes base integer
    [observe (instructions[5]'(by decide)) s, observe (instructions[6]'(by decide)) a,
      observe (instructions[7]'(by decide)) b] s c at run
  have events :
      [observe (instructions[5]'(by decide)) s, observe (instructions[6]'(by decide)) a,
        observe (instructions[7]'(by decide)) b] =
      [⟨address base 20, some (address (r64 s .x1) 16, 8), none⟩,
        ⟨address base 24, none, none⟩, ⟨address base 28, none, none⟩] := by
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, pc]
    rfl
  rw [events] at run
  have branch := cc64 (s.mem.read64 (address (r64 s .x1) 16)) (64#64)
  change ConditionHolds .CC b.pstate =
    decide ((s.mem.read64 (address (r64 s .x1) 16)).toNat < 64) at branch
  have target : c.pc = address base (if (s.mem.read64 (address (r64 s .x1) 16)).toNat < 64
      then 180 else 32) := by
    by_cases h : (s.mem.read64 (address (r64 s .x1) 16)).toNat < 64
    · have taken : ConditionHolds .CC b.pstate = true := by simpa only [h, decide_true] using branch
      simp [c, scalar, taken, h, State.setPC]
    · have fallthrough : ConditionHolds .CC b.pstate = false := by
        simpa only [h, decide_false] using branch
      simp [c, scalar, fallthrough, h, State.setPC]
  refine ⟨c, run, target, ?_, ?_, ?_, ?_⟩
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 32)).mem = s.mem
    split <;> rfl
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 32)).sp = s.sp
    split <;> rfl
  · change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 32)).status = .Running
    split <;> exact live
  · intro i apart
    have distinct : i ≠ 9#5 := apart
    change (if ConditionHolds .CC b.pstate = true then b.setPC (address base 180) else b.setPC (address base 32)).regs.read i = s.regs.read i
    split <;> simp [b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, distinct]

structure CapacityReady (s t : State) : Prop where
  sp : t.sp = s.sp - 80
  mem : t.mem = savedFrame s
  live : t.status = .Running
  unchanged : ∀ i : BitVec 5, i ≠ 29 → i ≠ 9 → t.regs.read i = s.regs.read i

private theorem readX1 {s t : State} (r : t.regs.read 1 = s.regs.read 1) :
    r64 t .x1 = r64 s .x1 := by simpa [r64, State.readReg64] using r

private theorem savedReadable {s : State} {a : Address} {w : Nat}
    (h : s.mem.canRead a w = true) : (savedFrame s).canRead a w = true :=
  writeWordReadable _ _ _ (writeWordReadable _ _ _ h)

theorem capacityPrefix {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (stackTrace p ++ capacityTrace p) g.state t ∧
      CapacityReady g.state t ∧ t.pc = address p.entry (4 * capacitySite p) ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.mem := by
  let p := key (os := os) l g.state
  let s := g.state
  let b := l.actualEntry
  have sLen : os.profile.stack = 0 := by cases os <;> rfl
  have stackEquals : p.stack os.profile = p.stackWritable := by
    simp [Public.stack, Public.stackWritable, sLen]
  have stackBounds : p.stackWritable.Disjoint p.boundsRegion := by
    rw [← stackEquals]
    exact h.geometry.exclusive _ (by simp [p]) _ (by simp [p])
  have boundsValid : p.boundsRegion.Valid := h.geometry.valid _ (by simp [p])
  obtain ⟨u, saved, frame, uPC, memFrame⟩ := savePrologue h
  have uLive : u.status = .Running := frame.live.trans h.live
  have boundsReg : r64 u .x1 = p.bounds := readX1 (frame.unchanged _ (by decide))
  have inputRead (i : Nat) (hi : i < 3) :
      u.mem.canRead (address p.bounds (8*i)) 8 = true := by
    rw [frame.mem]
    exact savedReadable (h.boundsReadable i hi)
  have capWord (i : Nat) (hi : i < 3) :
      u.mem.read64 (address p.bounds (8*i)) = s.mem.read64 (address p.bounds (8*i)) := by
    apply memFrame.read64
    intro j hj
    rw [address_add]
    intro onStack
    have inBounds : (p.boundsRegion).Contains (address p.bounds (8*i+j)) :=
      Quic.DerIntGet.contains_of_index _ boundsValid (by omega)
    exact stackBounds _ onStack inBounds
  have liveImage := wrapperImageOfFrame h (memFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have canRead8 : u.mem.canRead (address (r64 u .x1) 8) 8 = true := by
    rw [boundsReg]
    exact inputRead 1 (by decide)
  obtain ⟨v, span, vPc, vMem, vSp, vLive, vRegs⟩ := foundCheck liveImage uLive uPC canRead8
  rw [boundsReg] at span vPc
  have foundVal : (u.mem.read64 (address p.bounds 8)).toNat = p.foundCapacity :=
    congrArg BitVec.toNat (capWord 1 (by decide))
  rw [foundVal] at vPc
  have stable : ByteFrame p.stackWritable.Contains s.mem v.mem := vMem.symm ▸ memFrame
  have common : CapacityReady s v := ⟨vSp.trans frame.sp, vMem.trans frame.mem, vLive,
    fun j h29 h9 => (vRegs j h9).trans (frame.unchanged j h29)⟩
  by_cases found : p.foundCapacity < 8
  · have branch : v.pc = address b 180 := by simpa only [if_pos found] using vPc
    have run := appendStable saved span
    refine ⟨v, ?_, common, ?_, stable⟩
    · change StableExecutes b (integerActual l) (stackTrace p ++ capacityTrace p) s v
      simpa only [capacityTrace, if_pos found, List.append_nil] using run
    · change v.pc = address p.entry (4 * capacitySite p)
      simpa only [capacitySite, if_pos (Or.inl found : p.foundCapacity < 8 ∨ p.signatureCapacity < 64)] using branch
  · have branch : v.pc = address b 20 := by simpa only [if_neg found] using vPc
    have vBounds : r64 v .x1 = p.bounds := (readX1 (vRegs _ (by decide))).trans boundsReg
    have canRead16 : v.mem.canRead (address (r64 v .x1) 16) 8 = true := by
      rw [vBounds, vMem]
      exact inputRead 2 (by decide)
    have img := vMem.symm ▸ liveImage
    obtain ⟨w, sigSpan, wPC, wMem, wSp, wLive, wRegs⟩ := signatureCheck img vLive branch canRead16
    rw [vBounds] at sigSpan wPC
    have sigVal : (v.mem.read64 (address p.bounds 16)).toNat = p.signatureCapacity := by
      rw [vMem]
      exact congrArg BitVec.toNat (capWord 2 (by decide))
    rw [sigVal] at wPC
    refine ⟨w, ?_, ⟨wSp.trans common.sp, wMem.trans common.mem, wLive,
      fun j h29 h9 => (wRegs j h9).trans (common.unchanged j h29 h9)⟩, ?_, wMem.symm ▸ stable⟩
    · change StableExecutes b (integerActual l) (stackTrace p ++ capacityTrace p) s w
      simpa only [capacityTrace, if_neg found] using appendStable saved (appendStable span sigSpan)
    · change w.pc = address p.entry (4 * capacitySite p)
      by_cases sig : p.signatureCapacity < 64
      · simpa only [if_pos sig, capacitySite,
          if_pos (Or.inr sig : p.foundCapacity < 8 ∨ p.signatureCapacity < 64)] using wPC
      · have ok : ¬(p.foundCapacity < 8 ∨ p.signatureCapacity < 64) := fun h => h.elim found sig
        simpa only [if_neg sig, capacitySite, if_neg ok] using wPC

end Quic.DerSigGet.ARM64
