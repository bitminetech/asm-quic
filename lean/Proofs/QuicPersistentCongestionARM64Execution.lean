import Expected.QuicPersistentCongestionARM64Baseline
import Proofs.QuicPersistentCongestionARM64Decode
import Proofs.QuicPersistentCongestionARM64Steps

namespace Quic.PersistentCongestion.ARM64

open Arm64
open Quic.CCLost (relativeAddress Apart connectionSize)

private theorem fetch_at (base : Word) (m : Memory) (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨align, execute, contents⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  simp only [program, Program.fetchMem, align, execute, contents, decodes, Bool.not_true]
  rfl

private def Remaining (base : Word) (initial current : State) (budget : Nat)
    (path : List Nat) : Prop :=
  ∃ t, Fetched (program base) current (path.map (eventAt .arm (addresses base initial))) t ∧
    t.mem = referenceMemory initial ∧ NormalReturn initial t ∧ path.length ≤ budget

private theorem step_at {base : Word} {initial current : State} {budget : Nat} {path : List Nat}
    (i : Fin words.length) (loaded : HasImage base current.mem)
    (running : current.status = .Running)
    (pc : current.pc = relativeAddress base (4 * i.val))
    (tail : Remaining base initial ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) current)
      budget path)
    (observed : (observe current (instructions[i.val]'(by exact i.isLt))).2 =
      (eventAt .arm (addresses base initial) (4 * i.val)).2 := by
        first | rfl | simp [observe, eventAt, readOffset, writeOffset, addresses, conn,
          spanPtr, relativeAddress, BitVec.add_zero]) :
    Remaining base initial current (budget + 1) ((4 * i.val) :: path) := by
  obtain ⟨t, fetched, memory, returned, bounded⟩ := tail
  have event : observe current (instructions[i.val]'(by exact i.isLt)) =
      eventAt .arm (addresses base initial) (4 * i.val) := Prod.ext pc observed
  have stepFetch : (program base).fetchMem current.mem current.pc =
      some (instructions[i.val]'(by exact i.isLt)) := by
    rw [pc]
    exact fetch_at base current.mem loaded i
  refine ⟨t, ?_, memory, returned, Nat.succ_le_succ bounded⟩
  change Fetched _ _ (eventAt .arm (addresses base initial) (4 * i.val) :: _) _
  rw [← event]
  exact Fetched.next running stepFetch fetched

private theorem finish {base : Word} {initial current : State}
    (memory : current.mem = referenceMemory initial) (returned : NormalReturn initial current) :
    Remaining base initial current budget [] :=
  ⟨current, Fetched.done current, memory, returned, Nat.zero_le budget⟩

private def stage (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (memory : Memory) : State :=
  { s with pc := relativeAddress base site, regs := (s.regs.write 2 x2).write 3 x3,
           pstate := flags, mem := memory }

private theorem reg_write_replace (regs : RegFile) (r : BitVec 5) (x y : Word) :
    (regs.write r x).write r y = regs.write r y := by
  unfold RegFile.write
  congr
  funext k
  by_cases eq : k = r <;> simp [eq]

private theorem reg_write_reorder (regs : RegFile) (r q : BitVec 5) (x y : Word)
    (apart : r ≠ q) : (regs.write r x).write q y = (regs.write q y).write r x := by
  unfold RegFile.write
  congr
  funext k
  by_cases eqr : k = r
  · subst k
    simp [apart]
  · simp [eqr]

private theorem reg_write_same (regs : RegFile) (r : BitVec 5) :
    regs.write r (regs.read r) = regs := by
  cases regs
  unfold RegFile.read RegFile.write
  congr
  funext k
  by_cases eq : k = r <;> simp [eq]

private theorem stage_write2 (s : State) (base : Word) (site : Nat) (x2 x3 v : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).writeReg64 (.gpr 2) v = stage s base site v x3 flags m := by
  simp only [stage, State.writeReg64]
  rw [reg_write_reorder _ 3 2 _ _ (by decide), reg_write_replace]
  rfl

private theorem stage_write3 (s : State) (base : Word) (site : Nat) (x2 x3 v : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).writeReg64 (.gpr 3) v = stage s base site x2 v flags m := by
  simp only [stage, State.writeReg64, reg_write_replace]
  rfl

private theorem stage_flags (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags newFlags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).setPState newFlags = stage s base site x2 x3 newFlags m := rfl

private theorem stage_mem (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m n : Memory) :
    (stage s base site x2 x3 flags m).setMem n = stage s base site x2 x3 flags n := rfl

private theorem stage_pc (s : State) (base : Word) (site newSite : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).setPC (relativeAddress base newSite) =
      stage s base newSite x2 x3 flags m := rfl

private theorem stage_advance (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).advancePC = stage s base (site + 4) x2 x3 flags m := by
  simp only [stage, State.advancePC, relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stage_reg0 (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).readReg64 (.gpr 0) = conn s := rfl

private theorem stage_reg1 (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).readReg64 (.gpr 1) = spanPtr s := rfl

private theorem stage_reg2 (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).readReg64 (.gpr 2) = x2 := rfl

private theorem stage_reg3 (s : State) (base : Word) (site : Nat) (x2 x3 : Word)
    (flags : PState) (m : Memory) :
    (stage s base site x2 x3 flags m).readReg64 (.gpr 3) = x3 := rfl

private theorem write_frame (m : Memory) (p a value : Word)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem permissions_frame {m n : Memory} (a : Word) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    ∀ p, m.allPerm p a width = n.allPerm p a width := by
  intro p
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    rw [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    simp only [Memory.allPerm, Memory.perm, head, ih _ tail]

private theorem image_after_store {base p : Word} {m : Memory} (value : Word)
    (loaded : HasImage base m) (apart : Apart base 108 p 8) :
    HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨aligned, executable, contents⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have same (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply write_frame
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 27 := i.isLt
    exact apart (4 * i.val + j) (by omega) k hk
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write64 p value).canExec a 4 = true
    simpa only [Memory.canExec, permissions_frame a 4 same] using executable
  · change (m.write64 p value).read32 a = _
    rw [← contents]
    simp only [Memory.read32, Memory.read8, same 0 (by decide), same 1 (by decide),
      same 2 (by decide), same 3 (by decide)]
    rfl

private theorem writable_after_store {p a : Word} {m : Memory} (value : Word)
    (allowed : m.canWrite a 8 = true) (apart : Apart a 8 p 8) :
    (m.write64 p value).canWrite a 8 = true := by
  have same (i : Nat) (hi : i < 8) := write_frame m p (a + BitVec.ofNat 64 i) value (apart i hi)
  simpa only [Memory.canWrite, permissions_frame a 8 same] using allowed

private theorem code_apart_field {base : Word} {s : State} (e : Entry base s)
    (off : Nat) (bound : off + 8 ≤ connectionSize) :
    Apart base 108 (conn s + BitVec.ofNat 64 off) 8 := by
  intro i hi j hj equal
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  exact e.separateCode (off + j) (by omega) i hi equal.symm

private theorem fields_apart (base : Word) (a b : Nat) (both : a + 8 ≤ b ∨ b + 8 ≤ a)
    (aBound : a + 8 < 2^64) (bBound : b + 8 < 2^64) :
    Apart (base + BitVec.ofNat 64 a) 8 (base + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj equal
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  have equal' : base + BitVec.ofNat 64 (a + i) - base =
      base + BitVec.ofNat 64 (b + j) - base := congrArg (fun x : Word => x - base) equal
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at equal'
  have values := congrArg BitVec.toNat equal'
  simp only [BitVec.toNat_ofNat] at values
  omega

private theorem remaining_return {s : State} {base : Word} {x2 x3 : Word} {flags : PState}
    {m : Memory} (run : s.status = .Running) (image : HasImage base m)
    (writes : m = referenceMemory s) (budget : Nat) :
    Remaining base s (stage s base 100 x2 x3 flags m) (budget + 2) [100,104] := by
  let current := stage s base 100 x2 x3 flags m
  let atRet := (current.writeReg64 (.gpr 0) 0).advancePC
  let returned := atRet.setPC (s.readReg64 (.gpr 30))
  refine step_at ⟨25, by decide⟩ image run rfl ?_
  change Remaining base s ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) current)
    (budget + 1) _
  rw [mov_inst]
  change Remaining base s atRet (budget + 1) _
  refine step_at ⟨26, by decide⟩ image run ?_ ?_
  · simp [atRet, current, stage, State.advancePC, State.writeReg64,
      relativeAddress, BitVec.add_assoc]
  ·
    change Remaining base s ((program base).evalInst (.ret (.gpr 30)) atRet) budget _
    rw [ret_inst]
    change Remaining base s returned budget _
    refine finish (current := returned) writes ⟨rfl, run, rfl, ?_, rfl⟩
    intro r nonzero notTwo notThree
    change r ≠ 0#5 at nonzero
    change r ≠ 2#5 at notTwo
    change r ≠ 3#5 at notThree
    simp [returned, atRet, current, stage, State.advancePC, State.setPC,
      State.writeReg64, RegFile.read, RegFile.write, nonzero, notTwo, notThree]

set_option linter.unusedSimpArgs false in
private theorem overflow {base : Word} {s : State} (e : Entry base s)
    (tooLarge : (before s).variance >>> 62 ≠ 0) :
    Remaining base s s 5 [0,4,8,100,104] := by
  have refuses : ¬ ((before s).duration < (s.mem.read64 (spanPtr s)).toNat) := by
    have semantics := arithmetic (s.mem.read64 (spanPtr s)) (before s)
    simp only [exceedsChecked, if_neg tooLarge] at semantics
    exact fun h => by simp [h] at semantics
  have noWrite : referenceMemory s = s.mem := by simp [referenceMemory, refuses]
  let current1 := (s.writeReg64 (.gpr 2) (before s).variance).advancePC
  let current2 := (current1.writeReg64 (.gpr 3) ((before s).variance >>> 62)).advancePC
  let afterJump := current2.setPC (relativeAddress base 100)
  let afterStatus := (afterJump.writeReg64 (.gpr 0) 0).advancePC
  let afterReturn := afterStatus.setPC (s.readReg64 (.gpr 30))
  refine step_at ⟨0, by decide⟩ e.image e.running (by simpa [relativeAddress] using e.pc) ?_
  change Remaining base s ((program base).evalInst
    (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8e8)) s) 4 _
  rw [load_word _ _ _ _ _ e.readVariance]
  change Remaining base s current1 4 _
  refine step_at ⟨1, by decide⟩ e.image e.running ?_ ?_
  · simp [current1, State.advancePC, State.setPC, State.writeReg64, e.pc, relativeAddress]
  · change Remaining base s ((program base).evalInst
      (.bitfield .W64 .UBFM (.gpr 3) (.gpr 2) 62 63) current1) 3 _
    rw [lsr_inst]
    simp only [current1, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, if_pos, Nat.reduceMul]
    change Remaining base s current2 3 _
    refine step_at ⟨2, by decide⟩ e.image e.running ?_ ?_
    · simp [current2, current1, State.advancePC, State.setPC, State.writeReg64, e.pc,
        relativeAddress, BitVec.add_assoc]
    · change Remaining base s ((program base).evalInst (.cbz .W64 true (.gpr 3) 92) current2) 2 _
      rw [cbnz_inst]
      have shifted : current2.readReg64 (.gpr 3) = (before s).variance >>> 62 := by
        simp [current2, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
          RegFile.write, RegFile.read]
      rw [shifted, if_neg tooLarge]
      have jumped : current2.setPC (current2.pc + 92) = afterJump := by
        simp [afterJump, current2, current1, State.advancePC, State.setPC, State.writeReg64,
          e.pc, relativeAddress, BitVec.add_assoc]
      rw [jumped]
      refine step_at ⟨25, by decide⟩ e.image e.running (by rfl) ?_
      change Remaining base s ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) afterJump) 1 _
      rw [mov_inst]
      change Remaining base s afterStatus 1 _
      refine step_at ⟨26, by decide⟩ e.image e.running ?_ ?_
      · simp [afterStatus, afterJump, State.advancePC, State.setPC, State.writeReg64,
          relativeAddress, BitVec.add_assoc]
      · change Remaining base s ((program base).evalInst (.ret (.gpr 30)) afterStatus) 0 _
        rw [ret_inst]
        have link : afterStatus.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) := by
          simp [afterStatus, afterJump, current2, current1, State.advancePC, State.setPC,
            State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
        rw [link]
        change Remaining base s afterReturn 0 _
        refine finish (current := afterReturn) noWrite.symm ?_
        refine ⟨rfl, e.running, rfl, ?_, rfl⟩
        intro r nonzero notTwo notThree
        change r ≠ 0#5 at nonzero
        change r ≠ 2#5 at notTwo
        change r ≠ 3#5 at notThree
        simp [afterReturn, afterStatus, afterJump, current2, current1, State.advancePC, State.setPC,
          State.writeReg64, RegFile.write, RegFile.read, nonzero, notTwo, notThree]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem observes : ObservedExecution := by
  intro base s e
  let variance := (before s).variance
  let smooth := (before s).smoothedRTT
  let delay := (before s).maxAckDelay
  let latest := (before s).latestRTT
  let span := s.mem.read64 (spanPtr s)
  suffices replay : Remaining base s s 27 (sites .arm (controls (before s) span)) by
    simpa only [Remaining, observations, trace, List.length_map] using replay
  simp only [sites, controls]
  by_cases varianceFits : (before s).variance >>> 62 = 0
  case neg =>
    simp only [decide_eq_false varianceFits, Bool.false_eq_true, if_false]
    obtain ⟨t, fetched, memory, returned, bounded⟩ := overflow e varianceFits
    exact ⟨t, fetched, memory, returned, by decide⟩
  simp only [decide_eq_true varianceFits, if_true]
  let scaled := variance <<< 2
  let jitter := if 1000 ≤ scaled.toNat then scaled else (1000 : Word)
  let firstSum := jitter + smooth
  let pto := firstSum + delay
  let twice := pto + pto
  let elapsed := twice + pto
  simp only [ite_self, List.append_nil, List.cons_append, List.nil_append, decide_eq_true_eq]
  change Remaining base s s 27 ([0,4,8,12,16,20,24,28,32,36] ++
    (if !decide (unsignedOverflow jitter smooth) then [40,44,48] ++
      (if !decide (unsignedOverflow firstSum delay) then [52,56] ++
      (if !decide (unsignedOverflow pto pto) then [60,64] ++
      (if !decide (unsignedOverflow twice pto) then [68,72,76] ++
      (if elapsed.toNat < span.toNat then [80,84,88,92,96] else []) else []) else []) else []) else [])
    ++ [100,104])
  have checked : (if carry jitter smooth then false else if carry firstSum delay then false else
      if carry pto pto then false else if carry twice pto then false
      else decide (elapsed.toNat < span.toNat)) =
      decide ((before s).duration < span.toNat) := by
    have h := arithmetic span (before s)
    simpa only [exceedsChecked, if_pos varianceFits] using h
  have unchanged (rejects : decide ((before s).duration < span.toNat) = false) :
      s.mem = referenceMemory s := by simp [referenceMemory, span, decide_eq_false_iff_not.mp rejects]
  refine step_at ⟨0, by decide⟩ e.image e.running (by simpa [relativeAddress] using e.pc) ?_
  change Remaining base s ((program base).evalInst
    (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8e8)) s) 26 _
  rw [load_word _ _ _ _ _ e.readVariance]
  have afterLoad :
      (s.writeReg64 (.gpr 2) variance).advancePC =
        stage s base 4 variance (s.regs.read 3) s.pstate s.mem := by
    simp only [stage, State.writeReg64, State.advancePC]
    have stays : (s.regs.write 2 variance).read 3 = s.regs.read 3 := rfl
    rw [← stays, reg_write_same, e.pc]
    rfl
  change Remaining base s ((s.writeReg64 (.gpr 2) variance).advancePC) 26 _
  rw [afterLoad]
  refine step_at ⟨1, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bitfield .W64 .UBFM (.gpr 3) (.gpr 2) 62 63) _) 25 _
  simp only [lsr_inst, stage_reg2, stage_write3, stage_advance]
  refine step_at ⟨2, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.cbz .W64 true (.gpr 3) 92) _) 24 _
  have varianceFits' : variance >>> 62 = 0 := varianceFits
  simp only [cbnz_inst, stage_reg3, if_pos varianceFits', stage_advance]
  refine step_at ⟨3, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 62 61) _) 23 _
  simp only [lsl_inst, stage_reg2, stage_write2, stage_advance]
  refine step_at ⟨4, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 3) 1000 0) _) 22 _
  simp only [mov_inst, stage_write3, stage_advance]
  refine step_at ⟨5, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0) _) 21 _
  simp only [compare_inst, stage_reg2, stage_reg3, stage_flags, stage_advance]
  refine step_at ⟨6, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 3) .CS) _) 20 _
  rw [csel_inst]
  change Remaining base s ((stage s base 24 scaled 1000 (cmpFlags scaled 1000) s.mem).writeReg64
    (.gpr 2) (if (cmpFlags scaled 1000).c then scaled else 1000)).advancePC 20 _
  simp only [cmpFlags, compare_carry, decide_eq_true_eq, stage_write2, stage_advance]
  change Remaining base s (stage s base 28 jitter 1000 (cmpFlags scaled 1000) s.mem) 20 _
  refine step_at ⟨7, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x8e0)) _) 19 _
  rw [load_word _ _ _ _ _ (by simpa only [stage_reg0] using e.readSmooth)]
  simp only [stage_reg0, stage_write3, stage_advance]
  change Remaining base s (stage s base 32 jitter smooth (cmpFlags scaled 1000) s.mem) 19 _
  refine step_at ⟨8, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .ADDS (.gpr 2) (.gpr 2) (.gpr 3) .LSL 0) _) 18 _
  simp only [add_inst, stage_reg2, stage_reg3, stage_flags, stage_write2, stage_advance]
  refine step_at ⟨9, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bCond .CS 64) _) 17 _
  rw [bcs_inst]
  change Remaining base s (if (addFlags jitter smooth).c then _ else _) 17 _
  rw [addFlags, add_carry]
  by_cases over1 : carry jitter smooth
  · have decision : unsignedOverflow jitter smooth := over1
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    simp only [decide_eq_true over1, if_true]
    have jump : relativeAddress base 36 + 64#64 = relativeAddress base 100 := by
      simp [relativeAddress, BitVec.add_assoc]
    change Remaining base s ((stage s base 36 _ _ _ s.mem).setPC
      (relativeAddress base 36 + 64#64)) _ _
    rw [jump, stage_pc]
    apply remaining_return e.running e.image (unchanged ?_) 15
    simpa only [if_pos over1] using checked.symm
  simp only [decide_eq_false over1, Bool.false_eq_true, if_false, stage_advance]
  have decision1 : ¬ unsignedOverflow jitter smooth := over1
  simp only [decide_eq_false decision1, Bool.not_false, if_true, List.cons_append, List.nil_append]
  rw [if_neg over1] at checked
  refine step_at ⟨10, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x830)) _) 16 _
  rw [load_word _ _ _ _ _ (by simpa only [stage_reg0] using e.readDelay)]
  simp only [stage_reg0, stage_write3, stage_advance]
  change Remaining base s (stage s base 44 firstSum delay (addFlags jitter smooth) s.mem) 16 _
  refine step_at ⟨11, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .ADDS (.gpr 2) (.gpr 2) (.gpr 3) .LSL 0) _) 15 _
  simp only [add_inst, stage_reg2, stage_reg3, stage_flags, stage_write2, stage_advance]
  refine step_at ⟨12, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bCond .CS 52) _) 14 _
  rw [bcs_inst]
  change Remaining base s (if (addFlags firstSum delay).c then _ else _) 14 _
  rw [addFlags, add_carry]
  by_cases over2 : carry firstSum delay
  · have decision : unsignedOverflow firstSum delay := over2
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    simp only [decide_eq_true over2, if_true]
    have jump : relativeAddress base 48 + 52#64 = relativeAddress base 100 := by
      simp [relativeAddress, BitVec.add_assoc]
    change Remaining base s ((stage s base 48 _ _ _ s.mem).setPC
      (relativeAddress base 48 + 52#64)) _ _
    rw [jump, stage_pc]
    apply remaining_return e.running e.image (unchanged ?_) 12
    simpa only [if_pos over2] using checked.symm
  simp only [decide_eq_false over2, Bool.false_eq_true, if_false, stage_advance]
  have decision2 : ¬ unsignedOverflow firstSum delay := over2
  simp only [decide_eq_false decision2, Bool.not_false, if_true, List.cons_append, List.nil_append]
  rw [if_neg over2] at checked
  refine step_at ⟨13, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .ADDS (.gpr 3) (.gpr 2) (.gpr 2) .LSL 0) _) 13 _
  simp only [add_inst, stage_reg2, stage_flags, stage_write3, stage_advance]
  refine step_at ⟨14, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bCond .CS 44) _) 12 _
  rw [bcs_inst]
  change Remaining base s (if (addFlags pto pto).c then _ else _) 12 _
  rw [addFlags, add_carry]
  by_cases over3 : carry pto pto
  · have decision : unsignedOverflow pto pto := over3
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    simp only [decide_eq_true over3, if_true]
    have jump : relativeAddress base 56 + 44#64 = relativeAddress base 100 := by
      simp [relativeAddress, BitVec.add_assoc]
    change Remaining base s ((stage s base 56 _ _ _ s.mem).setPC
      (relativeAddress base 56 + 44#64)) _ _
    rw [jump, stage_pc]
    apply remaining_return e.running e.image (unchanged ?_) 10
    simpa only [if_pos over3] using checked.symm
  simp only [decide_eq_false over3, Bool.false_eq_true, if_false, stage_advance]
  have decision3 : ¬ unsignedOverflow pto pto := over3
  simp only [decide_eq_false decision3, Bool.not_false, if_true, List.cons_append, List.nil_append]
  rw [if_neg over3] at checked
  refine step_at ⟨15, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .ADDS (.gpr 2) (.gpr 3) (.gpr 2) .LSL 0) _) 11 _
  simp only [add_inst, stage_reg2, stage_reg3, stage_flags, stage_write2, stage_advance]
  refine step_at ⟨16, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bCond .CS 36) _) 10 _
  rw [bcs_inst]
  change Remaining base s (if (addFlags twice pto).c then _ else _) 10 _
  rw [addFlags, add_carry]
  by_cases over4 : carry twice pto
  · have decision : unsignedOverflow twice pto := over4
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    simp only [decide_eq_true over4, if_true]
    have jump : relativeAddress base 64 + 36#64 = relativeAddress base 100 := by
      simp [relativeAddress, BitVec.add_assoc]
    change Remaining base s ((stage s base 64 _ _ _ s.mem).setPC
      (relativeAddress base 64 + 36#64)) _ _
    rw [jump, stage_pc]
    apply remaining_return e.running e.image (unchanged ?_) 8
    simpa only [if_pos over4] using checked.symm
  simp only [decide_eq_false over4, Bool.false_eq_true, if_false, stage_advance]
  have decision4 : ¬ unsignedOverflow twice pto := over4
  simp only [decide_eq_false decision4, Bool.not_false, if_true, List.cons_append, List.nil_append]
  rw [if_neg over4] at checked
  refine step_at ⟨17, by decide⟩ e.image e.running rfl ?_ (observed := by
    change (some (spanPtr s + 0#64, 8), none) = (some (spanPtr s, 8), none)
    rw [BitVec.add_zero])
  change Remaining base s ((program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0)) _) 9 _
  have readSpan : s.mem.canRead (spanPtr s + 0#64) 8 = true := by
    rw [BitVec.add_zero]
    exact e.readSpan
  change Remaining base s ((program base).evalInst
    (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0))
    (stage s base 68 elapsed twice (addFlags twice pto) s.mem)) 9 _
  rw [load_word (program base) (stage s base 68 elapsed twice (addFlags twice pto) s.mem)
    3 1 0 readSpan]
  simp only [stage_reg1, stage_write3, stage_advance]
  change Remaining base s (stage s base 72 elapsed (s.mem.read64 (spanPtr s + 0#64))
    (addFlags twice pto) s.mem) 9 _
  rw [BitVec.add_zero]
  refine step_at ⟨18, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0) _) 8 _
  simp only [compare_inst, stage_reg2, stage_reg3, stage_flags, stage_advance]
  refine step_at ⟨19, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.bCond .CS 24) _) 7 _
  rw [bcs_inst]
  change Remaining base s (if (cmpFlags elapsed span).c then _ else _) 7 _
  rw [cmpFlags, compare_carry]
  by_cases short : span.toNat ≤ elapsed.toNat
  · simp only [decide_eq_true short, if_true, if_neg (Nat.not_lt_of_ge short), List.nil_append]
    have jump : relativeAddress base 76 + 24#64 = relativeAddress base 100 := by
      simp [relativeAddress, BitVec.add_assoc]
    change Remaining base s ((stage s base 76 _ _ _ s.mem).setPC
      (relativeAddress base 76 + 24#64)) _ _
    rw [jump, stage_pc]
    apply remaining_return e.running e.image (unchanged ?_) 5
    rw [decide_eq_false (Nat.not_lt_of_ge short)] at checked
    exact checked.symm
  simp only [decide_eq_false short, Bool.false_eq_true, if_false, stage_advance,
    if_pos (Nat.lt_of_not_ge short), List.cons_append, List.nil_append]
  refine step_at ⟨20, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8d0)) _) 6 _
  rw [load_word _ _ _ _ _ (by simpa only [stage_reg0] using e.readLatest)]
  simp only [stage_reg0, stage_write2, stage_advance]
  change Remaining base s (stage s base 84 latest span (cmpFlags elapsed span) s.mem) 6 _
  refine step_at ⟨21, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 3) 2400 0) _) 5 _
  simp only [mov_inst, stage_write3, stage_advance]
  refine step_at ⟨22, by decide⟩ e.image e.running rfl ?_
  change Remaining base s ((program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 0) 0x8b8)) _) 4 _
  rw [store_word _ _ _ _ _ (by simpa only [stage_reg0] using e.writeWindow)]
  simp only [stage_reg0, stage_reg3, stage_mem, stage_advance]
  let m1 := s.mem.write64 (conn s + 0x8b8) 2400
  have write2 : m1.canWrite (conn s + 0x8c8) 8 = true :=
    writable_after_store 2400 e.writeRecovery (fields_apart (conn s) 0x8c8 0x8b8
      (Or.inr (by decide)) (by decide) (by decide))
  have image1 : HasImage base m1 :=
    image_after_store (m := s.mem) (p := conn s + 0x8b8) 2400 e.image
      (code_apart_field e 0x8b8 (by decide))
  change Remaining base s (stage s base 92 latest 2400 (cmpFlags elapsed span) m1) 4 _
  refine step_at ⟨23, by decide⟩ image1 e.running rfl ?_
  change Remaining base s ((program base).evalInst (.str .X64 .xzr (.Offset (.gpr 0) 0x8c8)) _) 3 _
  rw [store_word _ _ _ _ _ (by simpa only [stage_reg0] using write2)]
  simp only [stage_reg0, stage_mem, stage_advance]
  let m2 := m1.write64 (conn s + 0x8c8) 0
  have write3 : m2.canWrite (conn s + 0x8d8) 8 = true :=
    writable_after_store 0 (writable_after_store 2400 e.writeMinimum
      (fields_apart (conn s) 0x8d8 0x8b8 (Or.inr (by decide)) (by decide) (by decide)))
      (fields_apart (conn s) 0x8d8 0x8c8 (Or.inr (by decide)) (by decide) (by decide))
  have image2 : HasImage base m2 :=
    image_after_store (m := m1) (p := conn s + 0x8c8) 0 image1
      (code_apart_field e 0x8c8 (by decide))
  change Remaining base s (stage s base 96 latest 2400 (cmpFlags elapsed span) m2) 3 _
  refine step_at ⟨24, by decide⟩ image2 e.running rfl ?_
  change Remaining base s ((program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 0) 0x8d8)) _) 2 _
  rw [store_word _ _ _ _ _ (by simpa only [stage_reg0] using write3)]
  simp only [stage_reg0, stage_reg2, stage_mem, stage_advance]
  let m3 := m2.write64 (conn s + 0x8d8) latest
  have image3 : HasImage base m3 :=
    image_after_store (m := m2) (p := conn s + 0x8d8) latest image2
      (code_apart_field e 0x8d8 (by decide))
  change Remaining base s (stage s base 100 latest 2400 (cmpFlags elapsed span) m3) 2 _
  apply remaining_return e.running image3 ?_ 0
  have longer : (before s).duration < (s.mem.read64 (spanPtr s)).toNat := by
    rw [decide_eq_true (Nat.lt_of_not_ge short)] at checked
    exact decide_eq_true_eq.mp checked.symm
  simp [m3, m2, m1, latest, referenceMemory, longer]

theorem no_reaction_if_variance_overflows : VarianceOverflowExpected := by
  intro base s e overflowed
  obtain ⟨t, fetched, memory, returned, bounded⟩ := overflow e overflowed
  have refuses : ¬ ((before s).duration < (s.mem.read64 (spanPtr s)).toNat) := by
    have semantics := arithmetic (s.mem.read64 (spanPtr s)) (before s)
    simp only [exceedsChecked, if_neg overflowed] at semantics
    exact fun h => by simp [h] at semantics
  exact ⟨t, _, fetched, by simpa [referenceMemory, refuses] using memory, returned, bounded⟩

theorem executes : ExecutionExpected := by
  intro base s entry
  obtain ⟨t, run, memory, abi, bound⟩ := observes base s entry
  exact ⟨t, observations base s, run, memory, abi, bound⟩

theorem byte_frame : Baseline.ARMFrame := by
  intro base s t _ memory addr unaffected
  rw [memory, referenceMemory]
  split
  · rw [write_frame _ _ _ _ (fun i hi equal => unaffected.2.2 ⟨i,hi,equal⟩),
      write_frame _ _ _ _ (fun i hi equal => unaffected.2.1 ⟨i,hi,equal⟩),
      write_frame _ _ _ _ (fun i hi equal => unaffected.1 ⟨i,hi,equal⟩)]
  · rfl

end Quic.PersistentCongestion.ARM64
