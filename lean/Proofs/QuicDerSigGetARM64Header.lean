import Proofs.QuicDerSigGetARM64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add region)
open Quic.DerIntGet.ARM64 (ByteFrame cc64 hi64 r64)
open Quic.Put24.Contract (Load)

def countTrace (p : Public) : List Access :=
  [⟨address p.entry 40, some (p.bounds, 8), none⟩, ⟨address p.entry 44, none, none⟩,
   ⟨address p.entry 48, none, none⟩] ++
  if p.count < 8 then [] else [⟨address p.entry 52, none, none⟩, ⟨address p.entry 56, none, none⟩]

def countEnd (p : Public) : Nat := if p.count < 8 ∨ 72 < p.count then 188 else 60

theorem savedArgsReadable (s : State) {a : Address} {w : Nat} (h : s.mem.canRead a w = true) :
    (savedArgs s).canRead a w = true := by
  unfold savedArgs savedFrame
  repeat apply writeWordReadable
  exact h

theorem countGate {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (ready : ArgsSaved g.state s) (pc : s.pc = address l.actualEntry 40)
    (prefixFrame : ByteFrame (key (os := os) l g.state).stackWritable.Contains g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (countTrace p) s t ∧
      ArgsSaved g.state t ∧ t.pc = address p.entry (countEnd p) ∧
      (r64 t .x9).toNat = p.count ∧ t.mem = s.mem := by
  let p := key (os := os) l g.state
  let b := l.actualEntry
  let a := scalar b s 10
  let c := scalar b a 11
  let d := scalar b c 12
  let e := scalar b d 13
  let f := scalar b e 14
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have stackEquals : p.stack os.profile = p.stackWritable := by simp [Public.stack, Public.stackWritable, stackSize]
  have stackBounds : p.stackWritable.Disjoint p.boundsRegion := by
    rw [← stackEquals]
    exact h.geometry.exclusive _ (by simp [p]) _ (by simp [p])
  have valid : p.boundsRegion.Valid := h.geometry.valid _ (by simp [p])
  have arg : r64 s .x1 = p.bounds := by
    exact ready.unchanged 1 (by decide) (by decide)
  have read : s.mem.canRead (address (r64 s .x1) 0) 8 = true := by
    rw [arg, ready.mem]
    exact savedArgsReadable _ (h.boundsReadable 0 (by decide))
  have readCount : (s.mem.read64 (address (r64 s .x1) 0)).toNat = p.count := by
    rw [arg]
    have stable : s.mem.read64 (address p.bounds 0) = g.state.mem.read64 (address p.bounds 0) := by
      apply prefixFrame.read64
      intro j hj
      rw [address_add]
      intro onStack
      exact stackBounds _ onStack (Quic.DerIntGet.contains_of_index _ valid (by omega))
    rw [stable, Quic.DerIntGet.address_zero]
    rfl
  have img := wrapperImageOfFrame h (prefixFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have one := step (integer := integerActual l) img ⟨10, by decide⟩ pc
    (show allowed s 10 from read) ready.live
  have two := step (integer := integerActual l) (s := a) img ⟨11, by decide⟩ (by rfl) trivial ready.live
  have three := step (integer := integerActual l) (s := c) img ⟨12, by decide⟩ (by rfl) trivial ready.live
  have start := appendStable one (appendStable two three)
  change StableExecutes b (integerActual l)
    [observe (instructions[10]'(by decide)) s, observe (instructions[11]'(by decide)) a,
      observe (instructions[12]'(by decide)) c] s d at start
  have trace : [observe (instructions[10]'(by decide)) s, observe (instructions[11]'(by decide)) a,
      observe (instructions[12]'(by decide)) c] =
    [⟨address b 40, some (p.bounds,8), none⟩, ⟨address b 44, none, none⟩, ⟨address b 48, none, none⟩] := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, pc]
    change [Access.mk (address b 40) (some (r64 s .x1 + 0#64,8)) none, Access.mk (address b 44) none none,
      Access.mk (address b 48) none none] = _
    rw [BitVec.add_zero, arg]
  rw [trace] at start
  have aCount : (r64 a .x9).toNat = p.count := readCount
  have compared : ConditionHolds .CC c.pstate = decide (p.count < 8) := by
    have bit := cc64 (r64 a .x9) 8
    change ConditionHolds .CC c.pstate = decide ((r64 a .x9).toNat < 8) at bit
    rwa [aCount] at bit
  have dMem : d.mem = s.mem := by
    change (if ConditionHolds .CC c.pstate = true then c.setPC (address b 188) else c.setPC (address b 52)).mem = _
    split <;> rfl
  have dSp : d.sp = s.sp := by
    change (if ConditionHolds .CC c.pstate = true then c.setPC (address b 188) else c.setPC (address b 52)).sp = _
    split <;> rfl
  have dLive : d.status = .Running := by
    change (if ConditionHolds .CC c.pstate = true then c.setPC (address b 188) else c.setPC (address b 52)).status = _
    split <;> exact ready.live
  have dRegs : ∀ j : BitVec 5, j ≠ 9 → d.regs.read j = s.regs.read j := by
    intro j apart
    have per : j ≠ 9#5 := apart
    change (if ConditionHolds .CC c.pstate = true then c.setPC (address b 188) else c.setPC (address b 52)).regs.read j = _
    split <;> simp [c, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, per]
  have dCount : (r64 d .x9).toNat = p.count := by
    change (r64 (if ConditionHolds .CC c.pstate = true then c.setPC (address b 188) else c.setPC (address b 52)) .x9).toNat = _
    split <;> exact aCount
  have dReady : ArgsSaved g.state d := ⟨dSp.trans ready.sp, dMem.trans ready.mem, dLive,
    fun j n29 n9 => (dRegs j n9).trans (ready.unchanged j n29 n9)⟩
  by_cases short : p.count < 8
  · refine ⟨d, ?_, dReady, ?_, dCount, dMem⟩
    · change StableExecutes b (integerActual l) (countTrace p) s d
      simpa only [countTrace, if_pos short, List.append_nil] using start
    · change d.pc = address p.entry (countEnd p)
      have yes : ConditionHolds .CC c.pstate = true := by simpa only [short, decide_true] using compared
      simp [d, scalar, State.setPC, yes, countEnd, short]
      rfl
  · have no : ConditionHolds .CC c.pstate = false := by simpa only [short, decide_false] using compared
    have atD : d.pc = address b 52 := by simp [d, scalar, State.setPC, no]
    have imgD : HasImage b d.mem := dMem.symm ▸ img
    have four := step (integer := integerActual l) imgD ⟨13, by decide⟩ atD trivial dLive
    have five := step (integer := integerActual l) (s := e) imgD ⟨14, by decide⟩ (by rfl) trivial dLive
    have resume := appendStable four five
    change StableExecutes b (integerActual l)
      [observe (instructions[13]'(by decide)) d, observe (instructions[14]'(by decide)) e] d f at resume
    have events : [observe (instructions[13]'(by decide)) d, observe (instructions[14]'(by decide)) e] =
        [⟨address b 52, none, none⟩, ⟨address b 56, none, none⟩] := by
      simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero,
        observe, Quic.DerIntGet.ARM64.observe, atD]
      rfl
    rw [events] at resume
    have comparedHigh : ConditionHolds .HI e.pstate = decide (72 < p.count) := by
      have bit := hi64 (r64 d .x9) 72
      change ConditionHolds .HI e.pstate = decide (72 < (r64 d .x9).toNat) at bit
      rwa [dCount] at bit
    have fMem : f.mem = d.mem := by
      change (if ConditionHolds .HI e.pstate = true then e.setPC (address b 188) else e.setPC (address b 60)).mem = _
      split <;> rfl
    have fSp : f.sp = d.sp := by
      change (if ConditionHolds .HI e.pstate = true then e.setPC (address b 188) else e.setPC (address b 60)).sp = _
      split <;> rfl
    have fLive : f.status = .Running := by
      change (if ConditionHolds .HI e.pstate = true then e.setPC (address b 188) else e.setPC (address b 60)).status = _
      split <;> exact dLive
    have fRegs : ∀ j : BitVec 5, f.regs.read j = d.regs.read j := by
      intro j
      change (if ConditionHolds .HI e.pstate = true then e.setPC (address b 188) else e.setPC (address b 60)).regs.read j = _
      split <;> rfl
    have fCount : (r64 f .x9).toNat = p.count := by
      change (r64 (if ConditionHolds .HI e.pstate = true then e.setPC (address b 188) else e.setPC (address b 60)) .x9).toNat = _
      split <;> exact dCount
    refine ⟨f, ?_, ⟨fSp.trans dReady.sp, fMem.trans dReady.mem, fLive,
      fun j n29 n9 => (fRegs j).trans (dReady.unchanged j n29 n9)⟩, ?_, fCount, fMem.trans dMem⟩
    · change StableExecutes b (integerActual l) (countTrace p) s f
      simpa only [countTrace, if_neg short] using appendStable start resume
    · change f.pc = address p.entry (countEnd p)
      simp [f, scalar, State.setPC, comparedHigh, countEnd, short]
      split <;> rfl

end Quic.DerSigGet.ARM64
