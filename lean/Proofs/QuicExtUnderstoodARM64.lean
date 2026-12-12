import Expected.QuicExtUnderstoodARM64Baseline
import Proofs.QuicExtUnderstoodReference
import Proofs.QuicExtUnderstoodBaseline

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

namespace Quic.ExtUnderstood.ARM64
open Arm64
open Quic.Baseline (Address)

private abbrev Word := BitVec 64

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchImage (base : Address) (m : Memory) (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (site base i.val) = some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem join {base s t u head tail}
    (first : Executes base head s t) (suffix : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop => exact suffix
  | next live loaded _ ih => exact .next live loaded (ih suffix)

private theorem stepAt (base : Address) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site base i.val)
    (exec : one base i s = t) (obs : observe (instructions[i.val]'(by exact i.isLt)) s = e) :
    Executes base [e] s t := by
  have f := fetchImage base s.mem loaded i
  rw [← pc] at f
  rw [← obs, ← exec]
  exact .next running f (.stop _)

private theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem sub64 (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem storeOther (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ i, i < 8 → a ≠ address p i) : (m.write64 p v).cells a = m.cells a := by
  have a0 : a ≠ p + 0#64 := apart 0 (by decide)
  have a1 : a ≠ p + 1#64 := apart 1 (by decide)
  have a2 : a ≠ p + 2#64 := apart 2 (by decide)
  have a3 : a ≠ p + 3#64 := apart 3 (by decide)
  have a4 : a ≠ p + 4#64 := apart 4 (by decide)
  have a5 : a ≠ p + 5#64 := apart 5 (by decide)
  have a6 : a ≠ p + 6#64 := apart 6 (by decide)
  have a7 : a ≠ p + 7#64 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2,
    if_neg a3, if_neg a4, if_neg a5, if_neg a6, if_neg a7]

private theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

private theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

private theorem storeRead (m : Memory) (p : Address) (v : Word) (bit : v = 0 ∨ v = 1) :
    (m.write64 p v).read64 p = v := by
  have atByte {m : Memory} {p : Address} {v : BitVec 8} :
      (m.write8 p v).read8 p = v := by
    simp [Memory.write8, Memory.read8]
  have other {m : Memory} {p a : Address} {v : BitVec 8} (apart : a ≠ p) :
      (m.write8 p v).read8 a = m.read8 a := by
    simp [Memory.write8, Memory.read8, apart]
  have apart (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro a
    exact h (by bv_omega)
  simp only [Memory.read64, Memory.write64]
  repeat first
    | rw [atByte]
    | rw [other (apart _ _ (by decide))]
  rcases bit with rfl | rfl <;> rfl

private theorem inside (p : Address) (extent i : Nat)
    (valid : (region p extent).Valid) (hi : i < extent) :
    (region p extent).Contains (address p i) := by
  change p.toNat + extent ≤ 2^64 at valid
  change p.toNat ≤ (address p i).toNat ∧ (address p i).toNat < p.toNat + extent
  unfold address
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega), hi]

private theorem preserveImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 100 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 25 := j.isLt
    have addr : address pc k = address base (4*j.val+k) := by
      simp [pc, site, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact apart i hi _ (by omega)
  have cell (k : Nat) (hk : k < 4) :
      (m.write64 p v).cells (address pc k) = m.cells (address pc k) :=
    storeOther m p _ v fun i hi => distinct k hk i hi
  have read (k : Nat) (hk : k < 4) :
      (m.write64 p v).read8 (address pc k) = m.read8 (address pc k) := by
    unfold Memory.read8
    rw [cell k hk]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, permWrite] using exec
  · rw [← word]
    change (m.write64 p v).read32 pc = m.read32 pc
    unfold Memory.read32
    have r0 : (m.write64 p v).read8 (pc + 0#64) = m.read8 (pc + 0#64) := read 0 (by decide)
    have r1 : (m.write64 p v).read8 (pc + 1#64) = m.read8 (pc + 1#64) := read 1 (by decide)
    have r2 : (m.write64 p v).read8 (pc + 2#64) = m.read8 (pc + 2#64) := read 2 (by decide)
    have r3 : (m.write64 p v).read8 (pc + 3#64) = m.read8 (pc + 3#64) := read 3 (by decide)
    simp only [r0, r1, r2, r3]

private def finished (s : State) : State :=
  ((s.setMem (s.mem.write64 (output s) (input s))).writeReg64 .x0 0).setPC (s.readReg64 .lr)

private theorem finish (base : Address) (s : State)
    (pc : s.pc = site base 22) (img : HasImage base s.mem) (live : s.status = .Running)
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 100 → address base j ≠ address (output s) i) :
    Executes base [writeAt base 88 (output s) 8, event base 92, event base 96] s
      (finished s) ∧ Frame s (finished s) := by
  let a := (s.setMem (s.mem.write64 (output s) (input s))).setPC (site base 23)
  let b := (a.writeReg64 .x0 0).setPC (site base 24)
  have ea : one base ⟨22, by decide⟩ s = a := by
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true := writable
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, write, a, State.advancePC, State.setMem,
      State.setPC, pc, pcAdvance, output, input]
  have eb : one base ⟨23, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, State.setMem, pcAdvance]
  have er : one base ⟨24, by decide⟩ b = finished s := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, finished, a, b, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have image' : HasImage base a.mem := preserveImage base (output s) s.mem (input s) img apart
  refine ⟨join (stepAt base s a ⟨22, by decide⟩ img live pc ea ?_) (join
    (stepAt base a b ⟨23, by decide⟩ image' live rfl eb rfl)
    (stepAt base b _ ⟨24, by decide⟩ image' live rfl er rfl)), ?_⟩
  · simp [observe, instructions, evalAddrMode, pc, site, writeAt, event, output]
  · refine ⟨?_, rfl⟩
    intro i z o th f g
    simp [finished, State.setMem, State.setPC, State.writeReg64, RegFile.read, RegFile.write, z]


private theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : State} {events other : List Access}
    (one : Executes base events s t)
    (two : Executes base other s u)
    (onePC : t.pc = ret) (twoPC : u.pc = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩

private theorem frameTrans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  constructor
  · intro i a b c d e
    exact (tu.1 i a b c d e).trans (st.1 i a b c d e)
  · have h := congrArg (fun t : State =>
      {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) tu.2
    exact h.trans st.2


open Quic.Put24.Contract (Load)

private def flags (w : RegWidth) (x y : Word) : PState :=
  ((evalAddSub w .SUBS x y).2).getD ⟨false, false, false, false⟩

private theorem countBranch (n : Word) :
    ConditionHolds .NE (flags .W64 n 3) = decide (n ≠ 3) := by
  change (!((AddWithCarry64 n (~~~3#64) true).1 == 0#64)) = _
  rw [sub64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne]
  bv_omega

private theorem firstBranch (b : BitVec 8) :
    ConditionHolds .NE (flags .W32 (b.zeroExtend 64) 85) = decide (b ≠ 85) := by
  simp only [flags, evalAddSub, if_true, Option.getD_some, ConditionHolds, AddWithCarry32]
  cases b
  decide +revert +kernel

private theorem secondBranch (b : BitVec 8) :
    ConditionHolds .NE (flags .W32 (b.zeroExtend 64) 29) = decide (b ≠ 29) := by
  simp only [flags, evalAddSub, if_true, Option.getD_some, ConditionHolds, AddWithCarry32]
  cases b
  decide +revert +kernel

private theorem suffixBranch (b : BitVec 8) :
    ConditionHolds .HI (flags .W32 (b.zeroExtend 64) 37) = decide (37 < b.toNat) := by
  have compare : decide (37#8 < b) = decide (37 < b.toNat) := rfl
  rw [← compare]
  simp only [flags, evalAddSub, if_true, Option.getD_some, ConditionHolds, AddWithCarry32]
  cases b
  decide +revert +kernel

private def compareAt (base : Address) (i : Nat) (s : State)
    (reg : Reg) (width : RegWidth) (value : Word) (k : Nat) : State :=
  let a := (s.writeReg64 reg value).setPC (site base (i+1))
  (a.setPState (flags width value (BitVec.ofNat 64 k))).setPC (site base (i+2))

private def checkAt (base : Address) (i : Nat) (s : State)
    (reg : Reg) (width : RegWidth) (value : Word) (k : Nat) (reject : Prop)
    [Decidable reject] : State :=
  (compareAt base i s reg width value k).setPC (site base (if reject then 21 else i+3))

set_option linter.unusedSimpArgs false

private theorem testCount (base : Address) (s : State)
    (pc : s.pc = site base 0) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (count s) 8 = true) :
    let n := s.mem.read64 (count s)
    Executes base [readAt base 0 (count s) 8, event base 4, event base 8] s
      (checkAt base 0 s .x1 .W64 n 3 (n ≠ 3)) := by
  let n := s.mem.read64 (count s)
  let a := (s.writeReg64 .x1 n).setPC (site base 1)
  let b := compareAt base 0 s .x1 .W64 n 3
  have ea : one base ⟨0, by decide⟩ s = a := by
    have readable : s.mem.canRead (s.readReg64 .x1) 8 = true := read
    simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, readable, n, a, count]
  have eb : one base ⟨1, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, flags, a, b, compareAt,
      n, State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      checkRegSPAligned, State.advancePC, State.setPC, State.setPState, pcAdvance, evalAddSub]
  have eq : site base 2 + 76#64 = site base 21 := by
    unfold site address
    bv_omega
  have ec : one base ⟨2, by decide⟩ b = checkAt base 0 s .x1 .W64 n 3 (n ≠ 3) := by
    change (if ConditionHolds .NE (flags .W64 n 3) then b.setPC (site base 2 + 76#64)
      else b.advancePC) = _
    rw [countBranch, eq]
    have pcNext : b.advancePC = b.setPC (site base 3) := by
      change b.setPC (site base 2 + 4#64) = _
      rw [pcAdvance]
    rw [pcNext]
    simp only [checkAt, decide_eq_true_eq]
    split <;> rfl
  refine join (stepAt base s a ⟨0, by decide⟩ img live pc ea ?_) (join
    (stepAt base a b ⟨1, by decide⟩ img live rfl eb rfl)
    (stepAt base b _ ⟨2, by decide⟩ img live rfl ec rfl))
  simp [observe, instructions, evalAddrMode, count, pc, site, readAt, event]


private theorem test_first (base : Address) (s : State)
    (pc : s.pc = site base 3) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (address (input s) 0) 1 = true) :
    let b := s.mem.read8 (address (input s) 0)
    Executes base [readAt base 12 (address (input s) 0) 1, event base 16, event base 20] s
      (checkAt base 3 s .x5 .W32 (b.zeroExtend 64) 85 (b ≠ 85)) := by
  let b := s.mem.read8 (address (input s) 0)
  let a := (s.writeReg64 .x5 (b.zeroExtend 64)).setPC (site base 4)
  let c := compareAt base 3 s .x5 .W32 (b.zeroExtend 64) 85
  have readable : s.mem.canRead (s.readReg64 .x0) 1 = true := by simpa [address, input] using read
  have ea : one base ⟨3, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, readable, b, a,
      input, address, BitVec.zeroExtend, BitVec.truncate]
  have eb : one base ⟨4, by decide⟩ a = c := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, flags, a, c, compareAt,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      checkRegSPAligned, State.advancePC, State.setPC, State.setPState, pcAdvance, evalAddSub]
  have eq : site base 5 + 64#64 = site base 21 := by
    unfold site address
    bv_omega
  have ec : one base ⟨5, by decide⟩ c = checkAt base 3 s .x5 .W32 (b.zeroExtend 64) 85 (b ≠ 85) := by
    change (if ConditionHolds .NE (flags .W32 (b.zeroExtend 64) 85) then c.setPC (site base 5 + 64#64)
      else c.advancePC) = _
    rw [firstBranch, eq]
    have pcNext : c.advancePC = c.setPC (site base 6) := by
      change c.setPC (site base 5 + 4#64) = _
      rw [pcAdvance]
    rw [pcNext]
    simp only [checkAt, decide_eq_true_eq]
    split <;> rfl
  refine join (stepAt base s a ⟨3, by decide⟩ img live pc ea ?_) (join
    (stepAt base a c ⟨4, by decide⟩ img live rfl eb rfl)
    (stepAt base c _ ⟨5, by decide⟩ img live rfl ec rfl))
  simp [observe, instructions, evalAddrMode, input, pc, site, readAt, event, address]

private theorem test_second (base : Address) (s : State)
    (pc : s.pc = site base 6) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (address (input s) 1) 1 = true) :
    let b := s.mem.read8 (address (input s) 1)
    Executes base [readAt base 24 (address (input s) 1) 1, event base 28, event base 32] s
      (checkAt base 6 s .x5 .W32 (b.zeroExtend 64) 29 (b ≠ 29)) := by
  let b := s.mem.read8 (address (input s) 1)
  let a := (s.writeReg64 .x5 (b.zeroExtend 64)).setPC (site base 7)
  let c := compareAt base 6 s .x5 .W32 (b.zeroExtend 64) 29
  have readable : s.mem.canRead (s.readReg64 .x0 + 1#64) 1 = true := read
  have ea : one base ⟨6, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, readable, b, a,
      input, address, BitVec.zeroExtend, BitVec.truncate]
  have eb : one base ⟨7, by decide⟩ a = c := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, flags, a, c, compareAt,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      checkRegSPAligned, State.advancePC, State.setPC, State.setPState, pcAdvance, evalAddSub]
  have eq : site base 8 + 52#64 = site base 21 := by
    unfold site address
    bv_omega
  have ec : one base ⟨8, by decide⟩ c = checkAt base 6 s .x5 .W32 (b.zeroExtend 64) 29 (b ≠ 29) := by
    change (if ConditionHolds .NE (flags .W32 (b.zeroExtend 64) 29) then c.setPC (site base 8 + 52#64)
      else c.advancePC) = _
    rw [secondBranch, eq]
    have pcNext : c.advancePC = c.setPC (site base 9) := by
      change c.setPC (site base 8 + 4#64) = _
      rw [pcAdvance]
    rw [pcNext]
    simp only [checkAt, decide_eq_true_eq]
    split <;> rfl
  refine join (stepAt base s a ⟨6, by decide⟩ img live pc ea ?_) (join
    (stepAt base a c ⟨7, by decide⟩ img live rfl eb rfl)
    (stepAt base c _ ⟨8, by decide⟩ img live rfl ec rfl))
  simp [observe, instructions, evalAddrMode, input, pc, site, readAt, event, address]

private theorem test_suffix (base : Address) (s : State)
    (pc : s.pc = site base 9) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (address (input s) 2) 1 = true) :
    let b := s.mem.read8 (address (input s) 2)
    Executes base [readAt base 36 (address (input s) 2) 1, event base 40, event base 44] s
      (checkAt base 9 s .x5 .W32 (b.zeroExtend 64) 37 (37 < b.toNat)) := by
  let b := s.mem.read8 (address (input s) 2)
  let a := (s.writeReg64 .x5 (b.zeroExtend 64)).setPC (site base 10)
  let c := compareAt base 9 s .x5 .W32 (b.zeroExtend 64) 37
  have readable : s.mem.canRead (s.readReg64 .x0 + 2#64) 1 = true := read
  have ea : one base ⟨9, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, readable, b, a,
      input, address, BitVec.zeroExtend, BitVec.truncate]
  have eb : one base ⟨10, by decide⟩ a = c := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, flags, a, c, compareAt,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      checkRegSPAligned, State.advancePC, State.setPC, State.setPState, pcAdvance, evalAddSub]
  have eq : site base 11 + 40#64 = site base 21 := by
    unfold site address
    bv_omega
  have ec : one base ⟨11, by decide⟩ c = checkAt base 9 s .x5 .W32 (b.zeroExtend 64) 37 (37 < b.toNat) := by
    change (if ConditionHolds .HI (flags .W32 (b.zeroExtend 64) 37) then c.setPC (site base 11 + 40#64)
      else c.advancePC) = _
    rw [suffixBranch, eq]
    have pcNext : c.advancePC = c.setPC (site base 12) := by
      change c.setPC (site base 11 + 4#64) = _
      rw [pcAdvance]
    rw [pcNext]
    simp only [checkAt, decide_eq_true_eq]
    split <;> rfl
  refine join (stepAt base s a ⟨9, by decide⟩ img live pc ea ?_) (join
    (stepAt base a c ⟨10, by decide⟩ img live rfl eb rfl)
    (stepAt base c _ ⟨11, by decide⟩ img live rfl ec rfl))
  simp [observe, instructions, evalAddrMode, input, pc, site, readAt, event, address]

private def mask (n : Word) : Word := (1#64 <<< (n.toNat % 64)) &&& 0x28000ac000

private def accepted (base : Address) (s : State) : State :=
  let shifted := 1#64 <<< ((s.readReg64 .x5).toNat % 64)
  let m := mask (s.readReg64 .x5)
  ((((s.writeReg64 .x3 shifted).writeReg64 .x4 0x28000ac000).setPState
    ⟨m.msb, m == 0, false, false⟩).writeReg64 .x0 (if m ≠ 0 then 1 else 0)).setPC (site base 22)

private theorem masked (base : Address) (s : State)
    (pc : s.pc = site base 12) (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base (sites base [48,52,56,60,64,68,72,76,80]) s (accepted base s) := by
  let n := s.readReg64 .x5
  let sh := 1#64 <<< (n.toNat % 64)
  let m := mask n
  let a := (s.writeReg64 .x3 1).setPC (site base 13)
  let b := (s.writeReg64 .x3 sh).setPC (site base 14)
  let c := (b.writeReg64 .x4 0xc000).setPC (site base 15)
  let d := (b.writeReg64 .x4 0xac000).setPC (site base 16)
  let e := (b.writeReg64 .x4 0x28000ac000).setPC (site base 17)
  let f := e.setPC (site base 18)
  let g := (f.setPState ⟨m.msb, m == 0, false, false⟩).setPC (site base 19)
  let h := (g.writeReg64 .x0 (if m ≠ 0 then 1 else 0)).setPC (site base 20)
  have ea : one base ⟨12, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, a,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  have eb : one base ⟨13, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execDataProc2,
      a, b, n, sh, State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, pcAdvance, shiftVal, shift64]
    funext i
    split <;> simp_all
  have ec : one base ⟨14, by decide⟩ b = c := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, b, c,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, pcAdvance]
  have ed : one base ⟨15, by decide⟩ c = d := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, c, d, b,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, pcAdvance]
    funext i
    split <;> simp_all
  have ee : one base ⟨16, by decide⟩ d = e := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, d, e, b,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, pcAdvance]
    funext i
    split <;> simp_all
  have ef : one base ⟨17, by decide⟩ e = f := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, e, f, b,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, pcAdvance]
    funext i
    split <;> simp_all
  have eg : one base ⟨18, by decide⟩ f = g := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
      shiftVal, shift64, f, e, b, g, sh, m, mask, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      State.setPState, State.advancePC, State.setPC, pcAdvance]
  have eh : one base ⟨19, by decide⟩ g = h := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, h,
      g, State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, pcAdvance]
  have ei : one base ⟨20, by decide⟩ h = accepted base s := by
    change h.setPC (site base 20 + 8#64) = _
    have hpc : site base 20 + 8#64 = site base 22 := by unfold site address; bv_omega
    rw [hpc]
    rfl
  exact join (stepAt base s a ⟨12, by decide⟩ img live pc ea
      (by simp [observe, instructions, pc, site, event])) (join
    (stepAt base a b ⟨13, by decide⟩ img live rfl eb rfl) (join
    (stepAt base b c ⟨14, by decide⟩ img live rfl ec rfl) (join
    (stepAt base c d ⟨15, by decide⟩ img live rfl ed rfl) (join
    (stepAt base d e ⟨16, by decide⟩ img live rfl ee rfl) (join
    (stepAt base e f ⟨17, by decide⟩ img live rfl ef rfl) (join
    (stepAt base f g ⟨18, by decide⟩ img live rfl eg rfl) (join
    (stepAt base g h ⟨19, by decide⟩ img live rfl eh rfl)
    (stepAt base h _ ⟨20, by decide⟩ img live rfl ei rfl))))))))

private def rejected (base : Address) (s : State) : State :=
  (s.writeReg64 .x0 0).setPC (site base 22)

private theorem reject (base : Address) (s : State)
    (pc : s.pc = site base 21) (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [event base 84] s (rejected base s) := by
  refine stepAt base s _ ⟨21, by decide⟩ img live pc ?_ ?_
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, rejected,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem frameCheck (base : Address) (i : Nat) (s : State) (r : Reg)
    (reg : r = .x1 ∨ r = .x5) (w : RegWidth) (b : Word) (k : Nat)
    (rej : Prop) [Decidable rej] : Frame s (checkAt base i s r w b k rej) := by
  refine ⟨?_, ?_⟩
  · intro i z o th f g
    rcases reg with rfl | rfl <;>
      simp [checkAt, compareAt, State.setPC, State.setPState, State.writeReg64, RegFile.read,
        RegFile.write, o, g]
  · rcases reg with rfl | rfl <;> rfl

private theorem frameReject (base : Address) (s : State) : Frame s (rejected base s) := by
  refine ⟨?_, rfl⟩
  intro i z o th f g
  simp [rejected, State.setPC, State.writeReg64, RegFile.read, RegFile.write, z]

private theorem frameAccept (base : Address) (s : State) : Frame s (accepted base s) := by
  refine ⟨?_, rfl⟩
  intro i z o th f g
  simp [accepted, State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write, z, th, f]

private theorem keep_reg {s t : State} (frame : Frame s t) (i : BitVec 5)
    (z : i ≠ 0) (o : i ≠ 1) (th : i ≠ 3) (f : i ≠ 4) (g : i ≠ 5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.readReg64, frame.1 i z o th f g]

private theorem maskResult (b : BitVec 8) (hb : ¬ 37 < b.toNat) :
    (if mask (b.zeroExtend 64) ≠ 0 then 1#64 else 0) =
      (if b = 14 ∨ b = 15 ∨ b = 17 ∨ b = 19 ∨ b = 35 ∨ b = 37 then 1#64 else 0) := by
  have bounded : b ≤ 37#8 := by change b.toNat ≤ 37; omega
  have eq : (b.zeroExtend 64).toNat % 64 = ((b.zeroExtend 64) &&& 63).toNat := by
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm
  unfold mask
  rw [eq]
  exact mask_evaluates b bounded


set_option maxHeartbeats 1500000 in
private theorem leaves {os : OS} (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.pc = site l.actualEntry 22 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      Frame s t ∧ input t = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  let n := s.mem.read64 (count s)
  let a := checkAt base 0 s .x1 .W64 n 3 (n ≠ 3)
  have ca := testCount base s (by simpa [site, address] using h.pc) h.image h.live h.countReadable
  have frameA := frameCheck base 0 s .x1 (.inl rfl) .W64 n 3 (n ≠ 3)
  have size : p.bytes.length = n.toNat := slice_length _ _ _
  by_cases hn : n = 3
  · have n3 : n.toNat = 3 := by rw [hn]; decide
    have pa : a.pc = site base 3 := by
      change site base (if n ≠ 3 then 21 else 3) = _
      rw [if_neg (not_not_intro hn)]
    have canRead (i : Nat) (hi : i < 3) : s.mem.canRead (address (input s) i) 1 = true :=
      h.spanReadable i (show i < n.toNat by rwa [n3])
    let x := s.mem.read8 (address (input s) 0)
    let y := s.mem.read8 (address (input s) 1)
    let z := s.mem.read8 (address (input s) 2)
    have preview : p.bytes = [UInt8.ofBitVec x, UInt8.ofBitVec y, UInt8.ofBitVec z] := by
      change slice s.mem.read8 (input s) n.toNat = _
      rw [n3, slice_three]
      dsimp only [x, y, z]
      rw [show address (input s) 0 = input s by simp [address]]
    have path : route p.bytes = route3 x y z := preview ▸ route_three x y z
    let b := checkAt base 3 a .x5 .W32 (x.zeroExtend 64) 85 (x ≠ 85#8)
    have cb := test_first base a pa h.image h.live (canRead 0 (by decide))
    have frameB := frameTrans frameA (frameCheck base 3 a .x5 (.inr rfl) .W32 (x.zeroExtend 64) 85 (x ≠ 85#8))
    by_cases hx : x = 85#8
    · have pb : b.pc = site base 6 := by
        change site base (if x ≠ 85#8 then 21 else 6) = _
        rw [if_neg (not_not_intro hx)]
      let c := checkAt base 6 b .x5 .W32 (y.zeroExtend 64) 29 (y ≠ 29#8)
      have cc := test_second base b pb h.image h.live (canRead 1 (by decide))
      have frameC := frameTrans frameB (frameCheck base 6 b .x5 (.inr rfl) .W32 (y.zeroExtend 64) 29 (y ≠ 29#8))
      by_cases hy : y = 29#8
      · have pc : c.pc = site base 9 := by
          change site base (if y ≠ 29#8 then 21 else 9) = _
          rw [if_neg (not_not_intro hy)]
        let d := checkAt base 9 c .x5 .W32 (z.zeroExtend 64) 37 (37 < z.toNat)
        have cd := test_suffix base c pc h.image h.live (canRead 2 (by decide))
        have frameD := frameTrans frameC (frameCheck base 9 c .x5 (.inr rfl) .W32 (z.zeroExtend 64) 37 (37 < z.toNat))
        by_cases hz : 37 < z.toNat
        · have pd : d.pc = site base 21 := by
            change site base (if 37 < z.toNat then 21 else 12) = _
            rw [if_pos hz]
          have re := reject base d pd h.image h.live
          refine ⟨rejected base d, ?_, rfl, rfl, h.live, frameTrans frameD (frameReject base d), ?_⟩
          · rw [trace, path, show route3 x y z = .highSuffix by simp [route3, hx, hy, hz]]
            exact join ca (join cb (join cc (join cd re)))
          · rw [preview, reference_bytes]
            change 0#64 = _
            rw [if_neg]
            · rfl
            rintro ⟨_, _, k⟩
            rcases k with eq | eq | eq | eq | eq | eq <;> rw [eq] at hz <;> contradiction
        · have pd : d.pc = site base 12 := by
            change site base (if 37 < z.toNat then 21 else 12) = _
            rw [if_neg hz]
          have re := masked base d pd h.image h.live
          refine ⟨accepted base d, ?_, rfl, rfl, h.live, frameTrans frameD (frameAccept base d), ?_⟩
          · rw [trace, path, show route3 x y z = .mask by simp [route3, hx, hy, hz]]
            exact join ca (join cb (join cc (join cd re)))
          · rw [preview, reference_bytes]
            change (if mask (z.zeroExtend 64) ≠ 0 then 1#64 else 0) = _
            simp only [show x = 85 from hx, show y = 29 from hy, true_and]
            exact maskResult z hz
      · have pc : c.pc = site base 21 := by
          change site base (if y ≠ 29#8 then 21 else 9) = _
          rw [if_pos hy]
        have re := reject base c pc h.image h.live
        refine ⟨rejected base c, ?_, rfl, rfl, h.live, frameTrans frameC (frameReject base c), ?_⟩
        · rw [trace, path, show route3 x y z = .wrongSecond by simp [route3, hx, hy]]
          exact join ca (join cb (join cc re))
        · rw [preview, reference_bytes]; simp [input, rejected, State.writeReg64, State.setPC,
            State.readReg64, RegFile.read, RegFile.write, hy]
    · have pb : b.pc = site base 21 := by
        change site base (if x ≠ 85#8 then 21 else 6) = _
        rw [if_pos hx]
      have re := reject base b pb h.image h.live
      refine ⟨rejected base b, ?_, rfl, rfl, h.live, frameTrans frameB (frameReject base b), ?_⟩
      · rw [trace, path, show route3 x y z = .wrongFirst by simp [route3, hx]]
        exact join ca (join cb re)
      · rw [preview, reference_bytes]; simp [input, rejected, State.writeReg64, State.setPC,
          State.readReg64, RegFile.read, RegFile.write, hx]
  · have pa : a.pc = site base 21 := by
      change site base (if n ≠ 3 then 21 else 3) = _
      rw [if_pos hn]
    have notSize : p.bytes.length ≠ 3 := by
      rw [size]
      exact fun e => hn (BitVec.eq_of_toNat_eq e)
    obtain ⟨path, value⟩ := wrong_length p.bytes notSize
    have re := reject base a pa h.image h.live
    refine ⟨rejected base a, ?_, rfl, rfl, h.live, frameTrans frameA (frameReject base a), ?_⟩
    · rw [trace, path]
      exact join ca re
    · rw [value]; rfl

private def offsets : List Nat := (List.range 25).map (Nat.mul 4)

private theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite os.profile offsets r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite os.profile offsets r i)) = true := by
      cases os <;> cases r <;> decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  simpa [ordinary, offsets, List.map_map, Function.comp_def, site] using
    approved_observation p g loc (approved _ loc hloc)

private theorem suffixTrace (p : Public) :
    (trace p).drop ((trace p).length - 3) =
      [writeAt p.entry 88 p.output 8, event p.entry 92, event p.entry 96] := by
  unfold trace
  cases route p.bytes <;> rfl

private theorem modelExec (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  obtain ⟨u, ran, pc, mem, live, frame, value⟩ := leaves l s h
  have outEq : output u = output s := keep_reg frame 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have lrEq : u.readReg64 .lr = s.readReg64 .lr :=
    keep_reg frame 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 100) :
      address base j ≠ address (output u) i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 100 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have wr : u.mem.canWrite (output u) 8 = true := by rw [outEq, mem]; exact h.outputWritable
  have im : HasImage base u.mem := mem ▸ h.image
  obtain ⟨ending, finalFrame⟩ := finish base u pc im live wr apart
  rw [outEq] at ending
  let t := finished u
  have ret : t.pc = callReturn l := by change u.readReg64 .lr = _; rw [lrEq]; exact h.link
  have combined := join ran ending
  have actual : Executes base (trace p) s t := by
    change Executes base ((trace p).take ((trace p).length - 3) ++
      [writeAt p.entry 88 p.output 8, event p.entry 92, event p.entry 96]) s t at combined
    rw [← suffixTrace p, List.take_append_drop] at combined
    exact combined
  refine ⟨t, ⟨actual, ret, ?_⟩, rfl, live, frameTrans frame finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    cases os <;> exact (traceSafe _ p h.geometry e member).1
  · change u.mem.write64 (output u) (input u) = _
    rw [mem, outEq, value]

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : State) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.1
    change t.mem.read64 p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read8 a = s.mem.read8 a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a)
    rw [mem]
    refine ⟨storeRead _ _ _ (reference_flag p.bytes), ?_, fun a => permWrite _ _ a _⟩
    intro a outside
    unfold Memory.read8
    rw [storeOther]
    intro i hi eq
    exact outside (eq ▸ address_inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have status := result l s t _ h run
    exact ⟨run.2.1, status.2.1, status.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 24
      unfold trace
      rw [List.length_map]
      cases route p.bytes <;> decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.ExtUnderstood.ARM64
