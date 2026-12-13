import Proofs.QuicCrxCompactARM64Fetch
import Proofs.QuicCrxCompactGeometry

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev CPU := Arm64.State

private theorem readSubset (m : Memory) (base : Word) (total i w : Nat)
    (extent : i + w ≤ total) (canRead : m.canRead base total = true) :
    m.canRead (offset base i) w = true := by
  have split (a : Word) (j k : Nat) :
      m.canRead a (j + k) = (m.canRead a j && m.canRead (offset a j) k) := by
    induction j generalizing a with
    | zero => simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree]
    | succ j ih =>
      rw [show j+1+k = (j+k)+1 by omega]
      have next (n : Nat) : m.canRead a (n+1) =
          (((m.perm a).r && !m.isLazyFree a) && m.canRead (a+1) n) := by
        simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_assoc,
          Bool.and_left_comm, Bool.and_comm]
      rw [next, next, ih, show a+1 = offset a 1 from rfl, offsetAdd]
      simp [Nat.add_comm 1 j, Bool.and_assoc]
  rw [show total = i + (w + (total - (i+w))) by omega, split, split] at canRead
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp canRead).2).1

private theorem nextSite (base : Word) (j : Nat) (s : CPU) (pc : s.pc = site base j) :
    s.advancePC = s.setPC (site base (j+1)) := by
  simp [State.advancePC, State.setPC, site, offset, pc, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]

def plain (base : Word) (i : Nat) : Observation :=
  ⟨⟨.fetch, site base i, 4⟩, [], []⟩

def countTrace (base space : Word) : List Observation :=
  ⟨⟨.fetch, base, 4⟩, [⟨.read, offset space countOffset, 8⟩], []⟩ ::
    [1, 2, 68, 69].map (plain base)

private theorem away {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i : Fin words.length) :
    site l.actualEntry i.val ≠ resume l := by
  intro eq
  have geom : Geometry os.profile (linkedImage os.profile) (key l s) := entry.2.1
  apply geom.resumeSeparate
  change (codeLoan (linkedImage os.profile) (key l s)).Contains (resume l)
  rw [← eq]
  have valid := geom.readValid (codeLoan (linkedImage os.profile) (key l s)) (by simp [reads])
  have size : (codeLoan (linkedImage os.profile) (key l s)).size = 288 := by
    cases os <;> rfl
  have bound : i.val < 72 := i.isLt
  exact fitContains (offsetFits _ valid (4 * i.val) 4 (by omega) (by decide) .fetch)

private theorem hiFour (value : Word) (over : 4 < value.toNat) :
    ConditionHolds .HI (AddWithCarry64 value (~~~4#64) true).2 = true := by
  have carry : (AddWithCarry64 value (~~~4#64) true).2.c = true := by
    change (1#65 + ((~~~4#64).setWidth 65 + value.setWidth 65)).msb = true
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
    omega
  have zero : (AddWithCarry64 value (~~~4#64) true).2.z = false := by
    change decide ((AddWithCarry64 value (~~~4#64) true).1 = 0) = false
    rw [decide_eq_false_iff_not]
    intro eq
    have nat := congrArg BitVec.toNat eq
    simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth] at nat
    omega
  simp only [ConditionHolds, carry, zero, Bool.not_false, Bool.and_self]

theorem excessiveCount {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s)
    (over : 4 < (s.cpu.mem.read64 (offset (reg s.cpu 0) countOffset)).toNat) :
    ∃ t, Chain ((machine os).step l) s (countTrace l.actualEntry (reg s.cpu 0)) t ∧
      (machine os).complete l t ∧ reg t.cpu 0 = 2 ∧ t.cpu.mem = s.cpu.mem ∧
      (machine os).abi l s t := by
  have loaded := entry.1
  let base := l.actualEntry
  let count := s.cpu.mem.read64 (offset (reg s.cpu 0) countOffset)
  let a := (s.cpu.writeReg64 (g 2) count).setPC (site base 1)
  let b := (a.setPState (AddWithCarry64 count (~~~4#64) true).2).setPC (site base 2)
  let c := b.setPC (site base 68)
  let d := (c.writeReg64 (g 0) 2).setPC (site base 69)
  let e := d.setPC (resume l)
  have read : s.cpu.mem.canRead (offset (reg s.cpu 0) countOffset) 8 = true :=
    readSubset s.cpu.mem (reg s.cpu 0) spaceSize countOffset 8 (by decide) loaded.spaceRead
  have pc : s.cpu.pc = site base 0 := by simpa [site, base] using loaded.pc
  have loadCount : (program base).evalInst instructions[0] s.cpu = a := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 2) (.Offset (g 0) 416)) s.cpu = a
    have permitted : s.cpu.mem.canRead (s.cpu.regs.read 0#5 + 416#64) 8 = true := read
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, permitted, a, count,
      State.readReg64, State.writeReg]
    exact nextSite base 0 _ pc
  have compareCount : (program base).evalInst instructions[1] a = b := by
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (g 2) 4 false) a = b
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, a, b, count,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
  have takeBranch : (program base).evalInst instructions[2] b = c := by
    change (program base).evalInst (.bCond .HI 264) b = c
    have flag : ConditionHolds .HI (AddWithCarry64 count 18446744073709551611#64 true).2 = true :=
      hiFour count over
    simp [Program.evalInst, execInstWithSvc, flag, c, b, State.setPC, State.setPState,
      site, offset, BitVec.add_assoc]
  have setStatus : (program base).evalInst instructions[68] c = d := by
    change (program base).evalInst (.moveWide .W64 .MOVZ (g 0) 2 0) c = d
    simp [Program.evalInst, execInstWithSvc, execMoveWide, c, d, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, site, offset, BitVec.add_assoc]
  have returnPC : (program base).evalInst instructions[69] d = e := by
    change (program base).evalInst (.ret (g 30)) d = e
    have link : reg d 30 = resume l := by
      simpa [d, c, b, a, State.readReg64, State.writeReg64, State.setPC, State.setPState,
        RegFile.read, RegFile.write] using loaded.link
    change d.setPC (reg d 30) = d.setPC (resume l)
    rw [link]
  let t : State := {s with cpu := e}
  refine ⟨t, ?_, rfl, ?_, rfl, ?_⟩
  · have f₀ := atStep (s := s) (t := {s with cpu := a}) (i := ⟨0, by decide⟩)
      loaded.image loaded.live pc (away entry _) loadCount rfl
      (o := ⟨⟨.fetch, base, 4⟩, [⟨.read, offset (reg s.cpu 0) countOffset, 8⟩], []⟩)
      (by simp [observe, instructions, loaded.pc, base, evalAddrMode, offset, countOffset])
    have f₁ := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨1, by decide⟩)
      loaded.image loaded.live rfl (away entry _) compareCount rfl (o := plain base 1) rfl
    have f₂ := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨2, by decide⟩)
      loaded.image loaded.live rfl (away entry _) takeBranch rfl (o := plain base 2) rfl
    have f₃ := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨68, by decide⟩)
      loaded.image loaded.live rfl (away entry _) setStatus rfl (o := plain base 68) rfl
    have f₄ := atStep (s := {s with cpu := d}) (t := t) (i := ⟨69, by decide⟩)
      loaded.image loaded.live rfl (away entry _) returnPC rfl (o := plain base 69) rfl
    exact chainAppend f₀ (chainAppend f₁ (chainAppend f₂ (chainAppend f₃ f₄)))
  · simp [t, e, d, c, b, a, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  · refine ⟨rfl, loaded.live, ?_, ?_, rfl, rfl⟩
    · intro r keep
      have n0 : r ≠ 0#5 := by intro eq; subst r; contradiction
      have n2 : r ≠ 2#5 := by intro eq; subst r; contradiction
      simp [t, e, d, c, b, a, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, n0, n2]
    · cases s
      rfl

theorem read64Layout (m : Memory) (p : Word) : word m.read8 p = m.read64 p := by
  unfold word
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [offset, Memory.read64, List.foldl_cons, List.foldl_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    (repeat first | rw [BitVec.getLsbD_append] |
      simp (config := {decide := true}) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge, Nat.reduceMul,
        Nat.reduceSub, if_true, if_false, Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.false_or, Bool.or_false, decide_true, decide_false]) <;> rfl

theorem excessiveCountExpected {os : OS} {l : Load os.profile} {s : State}
    (over : 4 < (s.cpu.mem.read64 (offset (reg s.cpu 0) countOffset)).toNat) :
    result (machine os) l s = (2, s.cpu.mem.read8) := by
  let state := decode s.cpu.mem.read8 (reg s.cpu 0) (reg s.cpu 1)
  have count : state.ranges.length = 5 := by
    have limit := Nat.min_eq_left (show 5 ≤
      (s.cpu.mem.read64 (offset (reg s.cpu 0) countOffset)).toNat by omega)
    simp only [state, decode, List.length_map, List.length_range, read64Layout]
    exact limit
  have invalid : Quic.Reference.CrxCompact.valid state = false := by
    simp [Quic.Reference.CrxCompact.valid, count]
  have status : Quic.Reference.CrxCompact.status state = 2 := by
    simp [Quic.Reference.CrxCompact.status, invalid]
  change expected s.cpu.mem.read8 (reg s.cpu 0) (reg s.cpu 1) = _
  unfold expected
  dsimp only
  rw [invalidRollback state (by rw [status]; decide), status]
  rfl

theorem excessiveCountAll {os : OS} {l : Load os.profile} {s t : State} {trace : List Observation}
    (entry : Entered (machine os) l s)
    (over : 4 < (s.cpu.mem.read64 (offset (reg s.cpu 0) countOffset)).toNat)
    (run : Chain ((machine os).step l) s trace t) :
    (∀ o ∈ trace, Safe os.profile (machine os).image (machine os |>.byte s) (key l s) o) ∧
    trace.length ≤ 5 ∧
    ((machine os).complete l t →
      trace = countTrace l.actualEntry (reg s.cpu 0) ∧
      ((machine os).status t, (machine os).byte t) = result (machine os) l s ∧
      (machine os).abi l s t) := by
  obtain ⟨finished, execution, complete, value, memory, abi⟩ := excessiveCount entry over
  have halt := stopped (base := l.actualEntry) complete
  obtain ⟨tail, whole, _⟩ :=
    chainPrefix (step := (machine os).step l) (deterministic l.actualEntry (resume l)) run execution halt
  have geometry : Geometry os.profile (linkedImage os.profile) (key l s) := entry.2.1
  have valid := geometry.readValid (codeLoan (linkedImage os.profile) (key l s)) (by simp [reads])
  have size : (codeLoan (linkedImage os.profile) (key l s)).size = 288 := by
    cases os <;> rfl
  have safeFetch (i : Nat) (hi : 4*i+4 ≤ 288) :
      FitsLive (codeLoan (linkedImage os.profile) (key l s)) ⟨.fetch, site l.actualEntry i, 4⟩ :=
    offsetFits _ valid (4 * i) 4 (by omega) (by decide) .fetch
  have safeWhole : ∀ o ∈ countTrace l.actualEntry (reg s.cpu 0),
      Safe os.profile (machine os).image (machine os |>.byte s) (key l s) o := by
    intro o mem
    simp [countTrace] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, by simpa [site] using safeFetch 0 (by decide), ?_⟩
      intro e eh
      simp only [List.mem_singleton] at eh
      subst e
      exact .inl (headerCountFits geometry)
    all_goals
      exact ⟨rfl, safeFetch _ (by decide), by simp [plain]⟩
  refine ⟨fun o mem => safeWhole o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · have eq := congrArg List.length whole
    simp [countTrace] at eq
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := (machine os).step l) (deterministic l.actualEntry (resume l))
        run execution (stopped (base := l.actualEntry) terminal) halt
    subst t
    refine ⟨traceEq, ?_, abi⟩
    rw [excessiveCountExpected over]
    exact Prod.ext value (by change finished.cpu.mem.read8 = s.cpu.mem.read8; rw [memory])

end Quic.CrxCompact.ARM64
