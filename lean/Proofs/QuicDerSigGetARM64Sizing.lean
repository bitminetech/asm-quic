import Proofs.QuicDerSigGetARM64Prologue

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.DerIntGet.ARM64 (ByteFrame r64)
open Quic.Put24.Contract (Load)

def sizingTrace (p : Public) : List Access :=
  stackTrace p ++ capacityTrace p ++
    [⟨address p.entry 180, none, none⟩, ⟨address p.entry 184, none, none⟩,
      ⟨address p.entry 204, some (p.sp - 80, 16), none⟩, ⟨address p.entry 208, none, none⟩]

theorem sizingFailure {os : OS} {l : Load os.profile} {g : Invocation} (loaded : Loaded os l g)
    (short : (key (os := os) l g.state).foundCapacity < 8 ∨
      (key (os := os) l g.state).signatureCapacity < 64) :
    let p := key (os := os) l g.state
    ∃ t : Invocation, (registered os).run l g (sizingTrace p) t ∧
      (registered os).mappedCalls l g (sizingTrace p) t ∧
      t.state.readReg64 .x0 = 1 ∧ t.state.sp = g.state.sp ∧ t.state.status = .Running ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → t.state.regs.read i = g.state.regs.read i) ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.state.mem := by
  let s := g.state
  let p := key (os := os) l s
  let b := l.actualEntry
  change p.foundCapacity < 8 ∨ p.signatureCapacity < 64 at short
  obtain ⟨u, pre, ready, atU, writes⟩ := capacityPrefix loaded
  have atU : u.pc = address b 180 := by
    change u.pc = address p.entry (4 * capacitySite p) at atU
    simpa only [capacitySite, if_pos short] using atU
  let a := scalar b u 45
  let c := scalar b a 46
  let d := scalar b c 51
  let t := scalar b d 52
  let f := s.sp - 80
  have img := wrapperImageOfFrame loaded (writes.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have valid' : (p.stack os.profile).Valid := loaded.geometry.valid _ (by simp [p,s])
  have valid : (region f 80).Valid := by simpa [Public.stack, stackSize] using valid'
  have readGrant (i : Nat) (hi : i < 10) : u.mem.canRead (address f (8*i)) 8 = true := by
    rw [ready.mem]
    apply writeWordReadable
    apply writeWordReadable
    exact (loaded.stackWord i hi).1
  have aligned : c.spAligned = true := by
    apply spAlignedOf
    change u.sp.toNat % 16 = 0
    rw [ready.sp]
    exact frameBaseAligned loaded.stackAligned
  have addressEq : address f 0 = f := Quic.DerIntGet.address_zero _
  have restoreGrant : allowed c 51 := by
    change c.spAligned = true ∧ u.mem.canRead (address u.sp 0) 8 = true ∧
      u.mem.canRead (address u.sp 8) 8 = true
    rw [ready.sp]
    exact ⟨aligned, readGrant 0 (by decide), readGrant 1 (by decide)⟩
  have one := step (integer := integerActual l) img ⟨45, by decide⟩ atU trivial ready.live
  have two := step (integer := integerActual l) (s := a) img ⟨46, by decide⟩ (by rfl) trivial ready.live
  have three := step (integer := integerActual l) (s := c) img ⟨51, by decide⟩ (by rfl) restoreGrant ready.live
  have four := step (integer := integerActual l) (s := d) img ⟨52, by decide⟩ (by rfl) trivial ready.live
  have tail := append one (append two (append three four))
  change Executes b (integerActual l)
    [observe (instructions[45]'(by decide)) u, observe (instructions[46]'(by decide)) a,
      observe (instructions[51]'(by decide)) c, observe (instructions[52]'(by decide)) d] u t at tail
  have events : [observe (instructions[45]'(by decide)) u,
      observe (instructions[46]'(by decide)) a, observe (instructions[51]'(by decide)) c,
      observe (instructions[52]'(by decide)) d] =
    [⟨address b 180, none, none⟩, ⟨address b 184, none, none⟩,
      ⟨address b 204, some (f, 16), none⟩, ⟨address b 208, none, none⟩] := by
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, atU]
    change [Access.mk (address b 180) none none, Access.mk (address b 184) none none,
      Access.mk (address b 204) (some (u.sp, 16)) none, Access.mk (address b 208) none none] = _
    rw [ready.sp]
  rw [events] at tail
  have run : Executes b (integerActual l) (sizingTrace p) s t := append pre tail
  have cap29 : u.mem.read64 u.sp = r64 s (.gpr 29) := by
    rw [ready.sp, ready.mem]
    change ((s.mem.write64 (address f 0) (r64 s (.gpr 29))).write64
      (address f 8) (r64 s .lr)).read64 f = _
    let m := s.mem.write64 (address f 0) (r64 s (.gpr 29))
    let n := m.write64 (address f 8) (r64 s .lr)
    calc
      n.read64 f = n.read64 (address f 0) := congrArg n.read64 addressEq.symm
      _ = m.read64 (address f 0) := frameWordOther f m _ 8 0 (by omega) (by decide) (by decide) valid
      _ = r64 s (.gpr 29) := Quic.DerIntGet.ARM64.readWordWrite _ _ _
  have cap30 : u.mem.read64 (address u.sp 8) = r64 s .lr := by
    rw [ready.sp, ready.mem]
    exact Quic.DerIntGet.ARM64.readWordWrite _ _ _
  have ret : t.pc = callReturn l := by
    change r64 d .lr = _
    have loadedLR : r64 d .lr = u.mem.read64 (address u.sp 8) := by
      simp [d, a, c, scalar, r64, State.readReg64, State.setPC, State.writeReg64, RegFile.read, RegFile.write]
    rw [loadedLR, cap30]
    exact loaded.link
  have textValid : (region b 212).Valid := by
    have h := loaded.geometry.valid (region p.entry imageARM64.length) (by simp [p,s])
    exact h
  have code (e : Access) (he : e ∈ sizingTrace p) : (region b 212).Contains e.pc := by
    have place (i : Nat) (hi : i < 212) : (region b 212).Contains (address b i) :=
      Quic.DerIntGet.contains_of_index _ textValid hi
    by_cases need : p.foundCapacity < 8
    · simp [sizingTrace, capacityTrace, stackTrace, need] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Quic.DerIntGet.address_zero] using place 0 (by decide)
      · exact place 4 (by decide)
      · exact place 8 (by decide)
      · exact place 12 (by decide)
      · exact place 16 (by decide)
      · exact place 180 (by decide)
      · exact place 184 (by decide)
      · exact place 204 (by decide)
      · exact place 208 (by decide)
    · simp [sizingTrace, capacityTrace, stackTrace, need] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Quic.DerIntGet.address_zero] using place 0 (by decide)
      · exact place 4 (by decide)
      · exact place 8 (by decide)
      · exact place 12 (by decide)
      · exact place 16 (by decide)
      · exact place 20 (by decide)
      · exact place 24 (by decide)
      · exact place 28 (by decide)
      · exact place 180 (by decide)
      · exact place 184 (by decide)
      · exact place 204 (by decide)
      · exact place 208 (by decide)
  have outside (e : Access) (he : e ∈ sizingTrace p) : e.pc ≠ callReturn l := by
    intro eq
    have border : ¬ (region b 212).Contains (callReturn l) := loaded.geometry.returnOutside.1
    apply border
    rw [← eq]
    exact code e he
  have sp : t.sp = s.sp := by
    change address u.sp 80 = s.sp
    rw [ready.sp]
    change (s.sp - 80#64) + 80#64 = s.sp
    bv_omega
  have nonvolatile (i : BitVec 5) (hi : 18 ≤ i.toNat) :
      t.regs.read i = s.regs.read i := by
    have h0 : i ≠ 0#5 := by intro eq; subst i; contradiction
    have h9 : i ≠ 9#5 := by intro eq; subst i; contradiction
    by_cases h29 : i = 29#5
    · subst i
      change (d.regs.read 29#5) = _
      simp [d, a, c, scalar, r64, State.readReg64, State.setPC, State.writeReg64,
        RegFile.read, RegFile.write, cap29]
    · by_cases h30 : i = 30#5
      · subst i
        change d.regs.read 30#5 = _
        simp [d, a, c, scalar, r64, State.readReg64, State.setPC, State.writeReg64,
          RegFile.read, RegFile.write, cap30]
      · change d.regs.read i = s.regs.read i
        simpa [d, a, c, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write,
          h0, h29, h30] using ready.unchanged i h29 h9
  refine ⟨⟨t, g.extents⟩, ⟨run, ret, outside, rfl⟩, .inl ⟨run, code⟩,
    ?_, sp, ready.live, nonvolatile, writes⟩
  simp [t, d, c, a, scalar, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem allSizingRuns {os : OS} {l : Load os.profile} {g t : Invocation} {es : List Access}
    (loaded : Loaded os l g)
    (short : (key (os := os) l g.state).foundCapacity < 8 ∨
      (key (os := os) l g.state).signatureCapacity < 64)
    (run : (registered os).run l g es t) :
    let p := key (os := os) l g.state
    es = sizingTrace p ∧ (registered os).mappedCalls l g es t ∧
      t.state.readReg64 .x0 = 1 ∧ t.state.sp = g.state.sp ∧ t.state.status = .Running ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → t.state.regs.read i = g.state.regs.read i) ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.state.mem := by
  obtain ⟨finish, finishRun, claims⟩ := sizingFailure loaded short
  have ⟨trace, state⟩ := unique run.1 finishRun.1 run.2.1 finishRun.2.1 run.2.2.1 finishRun.2.2.1
  have invocation : t = finish := by
    cases t
    cases finish
    simp_all only [registered]
  subst t
  subst es
  exact ⟨rfl, claims⟩

end Quic.DerSigGet.ARM64
