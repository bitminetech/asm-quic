import Expected.QuicCertAlgARM64Baseline
import Proofs.QuicCertAlgReference
import Proofs.QuicCertAlgBaseline
import Std.Tactic.BVDecide

set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace Quic.CertAlg.ARM64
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

private theorem storeRead (m : Memory) (p : Address) (v : Word) (bit : v = 0 ∨ v = 1 ∨ v = 2) :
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
  rcases bit with rfl | rfl | rfl <;> rfl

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
    (apart : ∀ i, i < 8 → ∀ j, j < 120 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 30 := j.isLt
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
  ((s.setMem (s.mem.write64 (output s) (s.readReg64 .x4))).writeReg64 .x0 0).setPC (s.readReg64 .lr)

private theorem finish (base : Address) (s : State)
    (pc : s.pc = site base 27) (img : HasImage base s.mem) (live : s.status = .Running)
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 120 → address base j ≠ address (output s) i) :
    Executes base [writeAt base 108 (output s) 8, event base 112, event base 116] s
      (finished s) ∧ Frame s (finished s) := by
  let a := (s.setMem (s.mem.write64 (output s) (s.readReg64 .x4))).setPC (site base 28)
  let b := (a.writeReg64 .x0 0).setPC (site base 29)
  have ea : one base ⟨27, by decide⟩ s = a := by
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true := writable
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, write, a, State.advancePC, State.setMem,
      State.setPC, pc, pcAdvance, output]
  have eb : one base ⟨28, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, State.setMem, pcAdvance]
  have er : one base ⟨29, by decide⟩ b = finished s := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, finished, a, b, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have image' : HasImage base a.mem := preserveImage base (output s) s.mem (s.readReg64 .x4) img apart
  refine ⟨join (stepAt base s a ⟨27, by decide⟩ img live pc ea ?_) (join
    (stepAt base a b ⟨28, by decide⟩ image' live rfl eb rfl)
    (stepAt base b _ ⟨29, by decide⟩ image' live rfl er rfl)), ?_⟩
  · simp [observe, instructions, evalAddrMode, pc, site, writeAt, event, output]
  · refine ⟨?_, rfl⟩
    intro i z th f g six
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


private theorem writeZero (s : State) (v : Word) : s.writeReg64 .xzr v = s := rfl

private def cmpFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem branchFor (a b : Word) :
    ConditionHolds .NE (cmpFlags a b) = decide (a ≠ b) := by
  change (!((AddWithCarry64 a (~~~b) true).1 == 0#64)) = _
  rw [sub64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne]
  bv_omega

private def writeAtSite (base : Address) (siteIndex : Nat) (s : State) (r : Reg)
    (v : Word) : State := (s.writeReg64 r v).setPC (site base siteIndex)

private def comparedAt (base : Address) (siteIndex : Nat) (s : State) (a b : Word) :=
  (s.setPState (cmpFlags a b)).setPC (site base siteIndex)

private theorem readAfterWrite (s : State) (r q : Reg) (v : Word)
    (hr : r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6)
    (hq : q = .x0 ∨ q = .x1 ∨ q = .x2 ∨ q = .lr) :
    (s.writeReg64 r v).readReg64 q = s.readReg64 q := by
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false

private theorem load_0 (base : Address) (s : State) (pc : s.pc = site base 0)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x1) 0) 8 = true) :
    let p := address (s.readReg64 .x1) 0
    Executes base [readAt base 0 p 8] s
      (writeAtSite base 1 s .x3 (s.mem.read64 p)) := by
  dsimp only
  apply stepAt base s _ ⟨0, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

private theorem load_4 (base : Address) (s : State) (pc : s.pc = site base 4)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 0) 8 = true) :
    let p := address (s.readReg64 .x0) 0
    Executes base [readAt base 16 p 8] s
      (writeAtSite base 5 s .x5 (s.mem.read64 p)) := by
  dsimp only
  apply stepAt base s _ ⟨4, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

private theorem load_11 (base : Address) (s : State) (pc : s.pc = site base 11)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 8) 2 = true) :
    let p := address (s.readReg64 .x0) 8
    Executes base [readAt base 44 p 2] s
      (writeAtSite base 12 s .x5 ((s.mem.read16 p).zeroExtend 64)) := by
  dsimp only
  apply stepAt base s _ ⟨11, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 8#64) 2 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

private theorem load_18 (base : Address) (s : State) (pc : s.pc = site base 18)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 0) 4 = true) :
    let p := address (s.readReg64 .x0) 0
    Executes base [readAt base 72 p 4] s
      (writeAtSite base 19 s .x5 ((s.mem.read32 p).zeroExtend 64)) := by
  dsimp only
  apply stepAt base s _ ⟨18, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 0#64) 4 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

private theorem load_23 (base : Address) (s : State) (pc : s.pc = site base 23)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 4) 1 = true) :
    let p := address (s.readReg64 .x0) 4
    Executes base [readAt base 92 p 1] s
      (writeAtSite base 24 s .x5 ((s.mem.read8 p).zeroExtend 64)) := by
  dsimp only
  apply stepAt base s _ ⟨23, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 4#64) 1 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

private theorem move_1 (base : Address) (s : State) (pc : s.pc = site base 1)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 4] s (writeAtSite base 2 s .x4 0x0) := by
  apply stepAt base s _ ⟨1, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem move_5 (base : Address) (s : State) (pc : s.pc = site base 5)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 20] s (writeAtSite base 6 s .x6 0x806) := by
  apply stepAt base s _ ⟨5, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem move_6 (base : Address) (s : State) (pc : s.pc = site base 6)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x806#64) :
    Executes base [event base 24] s (writeAtSite base 7 s .x6 0x862a0806) := by
  apply stepAt base s _ ⟨6, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

private theorem move_7 (base : Address) (s : State) (pc : s.pc = site base 7)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x862a0806#64) :
    Executes base [event base 28] s (writeAtSite base 8 s .x6 0xce48862a0806) := by
  apply stepAt base s _ ⟨7, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

private theorem move_8 (base : Address) (s : State) (pc : s.pc = site base 8)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0xce48862a0806#64) :
    Executes base [event base 32] s (writeAtSite base 9 s .x6 0x43dce48862a0806) := by
  apply stepAt base s _ ⟨8, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

private theorem move_14 (base : Address) (s : State) (pc : s.pc = site base 14)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 56] s (writeAtSite base 15 s .x4 0x1) := by
  apply stepAt base s _ ⟨14, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem move_19 (base : Address) (s : State) (pc : s.pc = site base 19)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 76] s (writeAtSite base 20 s .x6 0x306) := by
  apply stepAt base s _ ⟨19, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem move_20 (base : Address) (s : State) (pc : s.pc = site base 20)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x306#64) :
    Executes base [event base 80] s (writeAtSite base 21 s .x6 0x652b0306) := by
  apply stepAt base s _ ⟨20, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

private theorem move_26 (base : Address) (s : State) (pc : s.pc = site base 26)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 104] s (writeAtSite base 27 s .x4 0x2) := by
  apply stepAt base s _ ⟨26, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem test_2 (base : Address) (s : State) (pc : s.pc = site base 2)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x3
    let rhs : Word := 10
    Executes base [event base 8, event base 12] s
      (comparedAt base (if lhs ≠ rhs then 16 else 4) s lhs rhs) := by
  let lhs := s.readReg64 .x3
  let rhs : Word := 10
  let a := comparedAt base 3 s lhs rhs
  have ea : one base ⟨2, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 3 + 52#64 = site base 16 := by unfold site address; bv_omega
  have eb : one base ⟨3, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 16 else 4) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 3 + 52#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 4) := by
      change a.setPC (site base 3 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨2, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨3, by decide⟩ img live rfl eb rfl)

private theorem test_9 (base : Address) (s : State) (pc : s.pc = site base 9)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 36, event base 40] s
      (comparedAt base (if lhs ≠ rhs then 27 else 11) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 10 s lhs rhs
  have ea : one base ⟨9, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 10 + 68#64 = site base 27 := by unfold site address; bv_omega
  have eb : one base ⟨10, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 27 else 11) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 10 + 68#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 11) := by
      change a.setPC (site base 10 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨9, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨10, by decide⟩ img live rfl eb rfl)

private theorem test_12 (base : Address) (s : State) (pc : s.pc = site base 12)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := 0x0203
    Executes base [event base 48, event base 52] s
      (comparedAt base (if lhs ≠ rhs then 27 else 14) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := 0x0203
  let a := comparedAt base 13 s lhs rhs
  have ea : one base ⟨12, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 13 + 56#64 = site base 27 := by unfold site address; bv_omega
  have eb : one base ⟨13, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 27 else 14) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 13 + 56#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 14) := by
      change a.setPC (site base 13 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨12, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨13, by decide⟩ img live rfl eb rfl)

private theorem test_16 (base : Address) (s : State) (pc : s.pc = site base 16)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x3
    let rhs : Word := 5
    Executes base [event base 64, event base 68] s
      (comparedAt base (if lhs ≠ rhs then 27 else 18) s lhs rhs) := by
  let lhs := s.readReg64 .x3
  let rhs : Word := 5
  let a := comparedAt base 17 s lhs rhs
  have ea : one base ⟨16, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 17 + 40#64 = site base 27 := by unfold site address; bv_omega
  have eb : one base ⟨17, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 27 else 18) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 17 + 40#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 18) := by
      change a.setPC (site base 17 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨16, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨17, by decide⟩ img live rfl eb rfl)

private theorem test_21 (base : Address) (s : State) (pc : s.pc = site base 21)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 84, event base 88] s
      (comparedAt base (if lhs ≠ rhs then 27 else 23) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 22 s lhs rhs
  have ea : one base ⟨21, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 22 + 20#64 = site base 27 := by unfold site address; bv_omega
  have eb : one base ⟨22, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 27 else 23) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 22 + 20#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 23) := by
      change a.setPC (site base 22 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨21, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨22, by decide⟩ img live rfl eb rfl)

private theorem test_24 (base : Address) (s : State) (pc : s.pc = site base 24)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := 0x70
    Executes base [event base 96, event base 100] s
      (comparedAt base (if lhs ≠ rhs then 27 else 26) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := 0x70
  let a := comparedAt base 25 s lhs rhs
  have ea : one base ⟨24, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 25 + 8#64 = site base 27 := by unfold site address; bv_omega
  have eb : one base ⟨25, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 27 else 26) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 25 + 8#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 26) := by
      change a.setPC (site base 25 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨24, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨25, by decide⟩ img live rfl eb rfl)

private theorem pJump (base : Address) (s : State) (pc : s.pc = site base 15)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [event base 60] s (s.setPC (site base 27)) := by
  apply stepAt base s _ ⟨15, by decide⟩ img live pc
  · change s.setPC (s.pc + 48#64) = _
    rw [pc, show site base 15 + 48#64 = site base 27 by unfold site address; bv_omega]
  · simp [observe, instructions, pc, site, event]


private theorem packAppend {n : Nat} (high : BitVec n) (low : BitVec 8) :
    (high ++ low).setWidth 64 = ((high.setWidth 64) <<< 8) ||| low.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlo : i < 8
  · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, show ¬ 8 ≤ i by omega]
  · have step : i - 8 < 64 := by omega
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, step, show 8 ≤ i by omega]

private theorem packRead64 (m : Memory) (p : Address) :
    pack (slice m.read8 p 8) = m.read64 p := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, Memory.read64, byte, BitVec.add_assoc, BitVec.zeroExtend]
  generalize m.read8 (p + 1#64) = b1
  generalize m.read8 (p + 2#64) = b2
  generalize m.read8 (p + 3#64) = b3
  generalize m.read8 (p + 4#64) = b4
  generalize m.read8 (p + 5#64) = b5
  generalize m.read8 (p + 6#64) = b6
  generalize m.read8 (p + 7#64) = b7
  generalize m.read8 p = b0
  repeat rw [← packAppend]
  try rfl

private theorem packRead32 (m : Memory) (p : Address) :
    pack (slice m.read8 p 4) = (m.read32 p).zeroExtend 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, Memory.read32, byte, BitVec.add_assoc, BitVec.zeroExtend]
  generalize m.read8 (p + 1#64) = b1
  generalize m.read8 (p + 2#64) = b2
  generalize m.read8 (p + 3#64) = b3
  generalize m.read8 p = b0
  repeat rw [← packAppend]
  try rfl

private theorem packRead16 (m : Memory) (p : Address) :
    pack (slice m.read8 p 2) = (m.read16 p).zeroExtend 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, Memory.read16, byte, BitVec.add_assoc, BitVec.zeroExtend]
  generalize m.read8 (p + 1#64) = b1
  generalize m.read8 p = b0
  repeat rw [← packAppend]
  try rfl

private theorem packRead8 (m : Memory) (p : Address) :
    pack (slice m.read8 p 1) = (m.read8 p).zeroExtend 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, byte]

private theorem resultKind (bs : List UInt8) :
    (reference bs).2 = 0 ∨ (reference bs).2 = 1 ∨ (reference bs).2 = 2 := by
  rw [reference_correct, routeValue]
  cases route bs <;> decide

private theorem storeFrame (base : Address) (i : Nat) (s : State) (r : Reg) (v : Word)
    (scratch : r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6) : Frame s (writeAtSite base i s r v) := by
  rcases scratch with rfl | rfl | rfl | rfl <;> refine ⟨?_, rfl⟩ <;>
    intro i z th f g six <;>
    simp [writeAtSite, State.setPC, State.writeReg64, RegFile.read, RegFile.write, th, f, g, six]

private theorem compareFrame (base : Address) (i : Nat) (s : State) (a b : Word) :
    Frame s (comparedAt base i s a b) :=
  ⟨fun _ _ _ _ _ _ => rfl, rfl⟩

private theorem jumpFrame (base : Address) (i : Nat) (s : State) :
    Frame s (s.setPC (site base i)) :=
  ⟨fun _ _ _ _ _ _ => rfl, rfl⟩

private theorem keep_reg {s t : State} (f : Frame s t) (i : BitVec 5)
    (z : i ≠ 0#5) (th : i ≠ 3#5) (fou : i ≠ 4#5) (fiv : i ≠ 5#5) (six : i ≠ 6#5) :
    t.regs.read i = s.regs.read i := f.1 i z th fou fiv six

set_option maxHeartbeats 14000000 in
private theorem leaves {os : OS} (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.pc = site l.actualEntry 27 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      Frame s t ∧ t.readReg64 .x4 = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  change ∃ t, Executes base ((trace p).take ((trace p).length-3)) s t ∧
    t.pc = site base 27 ∧ t.mem = s.mem ∧ t.status = .Running ∧
    Frame s t ∧ t.readReg64 .x4 = (reference p.bytes).2
  let n := s.mem.read64 (count s)
  let ph := s.mem.read64 (address (input s) 0)
  let pt := (s.mem.read16 (address (input s) 8)).zeroExtend 64
  let eh := (s.mem.read32 (address (input s) 0)).zeroExtend 64
  let et := (s.mem.read8 (address (input s) 4)).zeroExtend 64
  have preview : route p.bytes = wordRoute n.toNat ph pt eh et := by
    change route (slice s.mem.read8 (input s) n.toNat) = _
    simpa [ph, pt, eh, et, packRead64, packRead16, packRead32, packRead8, address] using
      slice_route s.mem.read8 (input s) n.toNat
  let a := writeAtSite base 1 s .x3 n
  have firstPC : s.pc = site base 0 := by simpa [site, address, base] using h.pc
  have countRead : s.mem.canRead (address (s.readReg64 .x1) 0) 8 = true :=
    by simpa [address, count] using h.countReadable
  have ra : Executes base [readAt base 0 (count s) 8] s a := by
    simpa [a, count, n, address] using load_0 base s firstPC h.image h.live countRead
  have fa : Frame s a := storeFrame base 1 s .x3 n (by simp)
  let b := writeAtSite base 2 a .x4 0
  have rb := move_1 base a rfl h.image h.live
  have fb : Frame s b := frameTrans fa (storeFrame base 2 a .x4 0 (by simp))
  have rc := test_2 base b rfl h.image h.live
  change Executes base _ b (comparedAt base (if n ≠ 10#64 then 16 else 4) b n 10) at rc
  by_cases h10 : n = 10#64
  · rw [if_neg (not_not_intro h10)] at rc
    let c := comparedAt base 4 b n 10
    have fc : Frame s c := frameTrans fb (compareFrame base 4 b n 10)
    have n10 : n.toNat = 10 := by rw [h10]; decide
    have rd := load_4 base c rfl h.image h.live (h.spanReadable 0 8 (by change 8 ≤ n.toNat; omega))
    let d := writeAtSite base 5 c .x5 ph
    have fd : Frame s d := frameTrans fc (storeFrame base 5 c .x5 ph (by simp))
    have re := move_5 base d rfl h.image h.live
    let e := writeAtSite base 6 d .x6 0x0806
    have fe : Frame s e := frameTrans fd (storeFrame base 6 d .x6 0x0806 (by simp))
    have rf := move_6 base e rfl h.image h.live rfl
    let f := writeAtSite base 7 e .x6 0x862a0806
    have ff : Frame s f := frameTrans fe (storeFrame base 7 e .x6 0x862a0806 (by simp))
    have rg := move_7 base f rfl h.image h.live rfl
    let g := writeAtSite base 8 f .x6 0xce48862a0806
    have fg : Frame s g := frameTrans ff (storeFrame base 8 f .x6 0xce48862a0806 (by simp))
    have ri := move_8 base g rfl h.image h.live rfl
    let j := writeAtSite base 9 g .x6 0x043dce48862a0806
    have fj : Frame s j := frameTrans fg (storeFrame base 9 g .x6 0x043dce48862a0806 (by simp))
    have rk := test_9 base j rfl h.image h.live
    change Executes base _ j (comparedAt base (if ph ≠ 0x043dce48862a0806#64 then 27 else 11)
      j ph 0x043dce48862a0806) at rk
    by_cases head : ph = 0x043dce48862a0806#64
    · rw [if_neg (not_not_intro head)] at rk
      let k := comparedAt base 11 j ph 0x043dce48862a0806
      have fk : Frame s k := frameTrans fj (compareFrame base 11 j ph 0x043dce48862a0806)
      have rl := load_11 base k rfl h.image h.live
        (h.spanReadable 8 2 (by change 10 ≤ n.toNat; omega))
      let q := writeAtSite base 12 k .x5 pt
      have fq : Frame s q := frameTrans fk (storeFrame base 12 k .x5 pt (by simp))
      have rm := test_12 base q rfl h.image h.live
      change Executes base _ q (comparedAt base (if pt ≠ 0x0203#64 then 27 else 14) q pt 0x0203) at rm
      by_cases tail : pt = 0x0203#64
      · rw [if_neg (not_not_intro tail)] at rm
        let x := comparedAt base 14 q pt 0x0203
        have fx : Frame s x := frameTrans fq (compareFrame base 14 q pt 0x0203)
        have rn := move_14 base x rfl h.image h.live
        let y := writeAtSite base 15 x .x4 1
        have fy : Frame s y := frameTrans fx (storeFrame base 15 x .x4 1 (by simp))
        have rz := pJump base y rfl h.image h.live
        have path : route p.bytes = .p256 := by simp [preview, wordRoute, n10, head, tail]
        refine ⟨y.setPC (site base 27), ?_, rfl, rfl, h.live, frameTrans fy (jumpFrame base 27 y), ?_⟩
        · rw [trace, path]
          exact join ra (join rb (join rc (join rd (join re (join rf (join rg
            (join ri (join rk (join rl (join rm (join rn rz)))))))))))
        · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos tail] at rm
        have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, n10, head, tail]
        refine ⟨comparedAt base 27 q pt 0x0203, ?_, rfl, rfl, h.live,
          frameTrans fq (compareFrame base 27 q pt 0x0203), ?_⟩
        · rw [trace, path]
          exact join ra (join rb (join rc (join rd (join re (join rf (join rg (join ri (join rk (join rl rm)))))))))
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos head] at rk
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, n10, head]
      refine ⟨comparedAt base 27 j ph 0x043dce48862a0806, ?_, rfl, rfl, h.live,
        frameTrans fj (compareFrame base 27 j ph 0x043dce48862a0806), ?_⟩
      · rw [trace, path]
        exact join ra (join rb (join rc (join rd (join re (join rf (join rg (join ri rk)))))))
      · rw [reference_correct, routeValue, path]; rfl
  · rw [if_pos h10] at rc
    let c := comparedAt base 16 b n 10
    have fc : Frame s c := frameTrans fb (compareFrame base 16 b n 10)
    have n10 : n.toNat ≠ 10 := fun e => h10 (BitVec.eq_of_toNat_eq e)
    have rd := test_16 base c rfl h.image h.live
    change Executes base _ c (comparedAt base (if n ≠ 5#64 then 27 else 18) c n 5) at rd
    by_cases h5 : n = 5#64
    · rw [if_neg (not_not_intro h5)] at rd
      let d := comparedAt base 18 c n 5
      have fd : Frame s d := frameTrans fc (compareFrame base 18 c n 5)
      have n5 : n.toNat = 5 := by rw [h5]; decide
      have re := load_18 base d rfl h.image h.live
        (h.spanReadable 0 4 (by change 4 ≤ n.toNat; omega))
      let e := writeAtSite base 19 d .x5 eh
      have fe : Frame s e := frameTrans fd (storeFrame base 19 d .x5 eh (by simp))
      have rf := move_19 base e rfl h.image h.live
      let f := writeAtSite base 20 e .x6 0x0306
      have ff : Frame s f := frameTrans fe (storeFrame base 20 e .x6 0x0306 (by simp))
      have rg := move_20 base f rfl h.image h.live rfl
      let g := writeAtSite base 21 f .x6 0x652b0306
      have fg : Frame s g := frameTrans ff (storeFrame base 21 f .x6 0x652b0306 (by simp))
      have ri := test_21 base g rfl h.image h.live
      change Executes base _ g (comparedAt base (if eh ≠ 0x652b0306#64 then 27 else 23) g eh 0x652b0306) at ri
      by_cases head : eh = 0x652b0306#64
      · rw [if_neg (not_not_intro head)] at ri
        let j := comparedAt base 23 g eh 0x652b0306
        have fj : Frame s j := frameTrans fg (compareFrame base 23 g eh 0x652b0306)
        have rk := load_23 base j rfl h.image h.live
          (h.spanReadable 4 1 (by change 5 ≤ n.toNat; omega))
        let k := writeAtSite base 24 j .x5 et
        have fk : Frame s k := frameTrans fj (storeFrame base 24 j .x5 et (by simp))
        have rl := test_24 base k rfl h.image h.live
        change Executes base _ k (comparedAt base (if et ≠ 0x70#64 then 27 else 26) k et 0x70) at rl
        by_cases tail : et = 0x70#64
        · rw [if_neg (not_not_intro tail)] at rl
          let q := comparedAt base 26 k et 0x70
          have fq : Frame s q := frameTrans fk (compareFrame base 26 k et 0x70)
          have rm := move_26 base q rfl h.image h.live
          have path : route p.bytes = .ed := by simp [preview, wordRoute, n10, n5, head, tail]
          refine ⟨writeAtSite base 27 q .x4 2, ?_, rfl, rfl, h.live,
            frameTrans fq (storeFrame base 27 q .x4 2 (by simp)), ?_⟩
          · rw [trace, path]
            exact join ra (join rb (join rc (join rd (join re (join rf (join rg (join ri (join rk (join rl rm)))))))))
          · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos tail] at rl
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, n10, n5, head, tail]
          refine ⟨comparedAt base 27 k et 0x70, ?_, rfl, rfl, h.live,
            frameTrans fk (compareFrame base 27 k et 0x70), ?_⟩
          · rw [trace, path]
            exact join ra (join rb (join rc (join rd (join re (join rf (join rg (join ri (join rk rl))))))))
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos head] at ri
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, n10, n5, head]
        refine ⟨comparedAt base 27 g eh 0x652b0306, ?_, rfl, rfl, h.live,
          frameTrans fg (compareFrame base 27 g eh 0x652b0306), ?_⟩
        · rw [trace, path]
          exact join ra (join rb (join rc (join rd (join re (join rf (join rg ri))))))
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos h5] at rd
      have n5 : n.toNat ≠ 5 := fun e => h5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, n10, n5]
      refine ⟨comparedAt base 27 c n 5, ?_, rfl, rfl, h.live,
        frameTrans fc (compareFrame base 27 c n 5), ?_⟩
      · rw [trace, path]
        exact join ra (join rb (join rc rd))
      · rw [reference_correct, routeValue, path]; rfl

private def offsets : List Nat := (List.range 30).map (Nat.mul 4)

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
      [writeAt p.entry 108 p.output 8, event p.entry 112, event p.entry 116] := by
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
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 120) :
      address base j ≠ address (output u) i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 120 j (by cases os <;> exact h.geometry.codeValid) hj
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
      [writeAt p.entry 108 p.output 8, event p.entry 112, event p.entry 116]) s t at combined
    rw [← suffixTrace p, List.take_append_drop] at combined
    exact combined
  refine ⟨t, ⟨actual, ret, ?_⟩, rfl, live, frameTrans frame finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    cases os <;> exact (traceSafe _ p h.geometry e member).1
  · change u.mem.write64 (output u) (u.readReg64 .x4) = _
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
    refine ⟨storeRead _ _ _ (resultKind p.bytes), ?_, fun a => permWrite _ _ a _⟩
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

end Quic.CertAlg.ARM64
