import Expected.QuicCertSpkiARM64Baseline
import Proofs.QuicCertSpkiReference
import Proofs.QuicCertSpkiBaseline

set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace Quic.CertSpki.ARM64
open Arm64
open Quic.Baseline (Address)

abbrev Word := BitVec 64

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

theorem stepAt (base : Address) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site base i.val)
    (exec : one base i s = t) (obs : observe (instructions[i.val]'(by exact i.isLt)) s = e) :
    Executes base [e] s t := by
  have f := fetchImage base s.mem loaded i
  rw [← pc] at f
  rw [← obs, ← exec]
  exact .next running f (.stop _)

theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem sub64 (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

theorem storeOther (m : Memory) (p a : Address) (v : Word)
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

theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

theorem storeRead (m : Memory) (p : Address) (v : Word) (bit : v = 0 ∨ v = 1 ∨ v = 2) :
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

theorem inside (p : Address) (extent i : Nat)
    (valid : (region p extent).Valid) (hi : i < extent) :
    (region p extent).Contains (address p i) := by
  change p.toNat + extent ≤ 2^64 at valid
  change p.toNat ≤ (address p i).toNat ∧ (address p i).toNat < p.toNat + extent
  unfold address
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega), hi]

theorem preserveImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 184 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 46 := j.isLt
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

def finished (s : State) : State :=
  ((s.setMem (s.mem.write64 (output s) (s.readReg64 .x4))).writeReg64 .x0 0).setPC (s.readReg64 .lr)

theorem finish (base : Address) (s : State)
    (pc : s.pc = site base 43) (img : HasImage base s.mem) (live : s.status = .Running)
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 184 → address base j ≠ address (output s) i) :
    Executes base [writeAt base 172 (output s) 8, event base 176, event base 180] s
      (finished s) ∧ Frame s (finished s) := by
  let a := (s.setMem (s.mem.write64 (output s) (s.readReg64 .x4))).setPC (site base 44)
  let b := (a.writeReg64 .x0 0).setPC (site base 45)
  have ea : one base ⟨43, by decide⟩ s = a := by
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true := writable
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, write, a, State.advancePC, State.setMem,
      State.setPC, pc, pcAdvance, output]
  have eb : one base ⟨44, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, State.setMem, pcAdvance]
  have er : one base ⟨45, by decide⟩ b = finished s := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, finished, a, b, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have image' : HasImage base a.mem := preserveImage base (output s) s.mem (s.readReg64 .x4) img apart
  refine ⟨join (stepAt base s a ⟨43, by decide⟩ img live pc ea ?_) (join
    (stepAt base a b ⟨44, by decide⟩ image' live rfl eb rfl)
    (stepAt base b _ ⟨45, by decide⟩ image' live rfl er rfl)), ?_⟩
  · simp [observe, instructions, evalAddrMode, pc, site, writeAt, event, output]
  · refine ⟨?_, rfl⟩
    intro i z th f g six
    simp [finished, State.setMem, State.setPC, State.writeReg64, RegFile.read, RegFile.write, z]


theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

theorem uniqueReturn {base ret : Address} {s t u : State} {events other : List Access}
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

theorem frameTrans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  constructor
  · intro i a b c d e
    exact (tu.1 i a b c d e).trans (st.1 i a b c d e)
  · have h := congrArg (fun t : State =>
      {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) tu.2
    exact h.trans st.2


open Quic.Put24.Contract (Load)


theorem writeZero (s : State) (v : Word) : s.writeReg64 .xzr v = s := rfl

def cmpFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem branchFor (a b : Word) :
    ConditionHolds .NE (cmpFlags a b) = decide (a ≠ b) := by
  change (!((AddWithCarry64 a (~~~b) true).1 == 0#64)) = _
  rw [sub64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne]
  bv_omega

def writeAtSite (base : Address) (siteIndex : Nat) (s : State) (r : Reg)
    (v : Word) : State := (s.writeReg64 r v).setPC (site base siteIndex)

def comparedAt (base : Address) (siteIndex : Nat) (s : State) (a b : Word) :=
  (s.setPState (cmpFlags a b)).setPC (site base siteIndex)

theorem readAfterWrite (s : State) (r q : Reg) (v : Word)
    (hr : r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6)
    (hq : q = .x0 ∨ q = .x1 ∨ q = .x2 ∨ q = .lr) :
    (s.writeReg64 r v).readReg64 q = s.readReg64 q := by
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false

theorem load_0 (base : Address) (s : State) (pc : s.pc = site base 0)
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

theorem load_4 (base : Address) (s : State) (pc : s.pc = site base 4)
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

theorem load_11 (base : Address) (s : State) (pc : s.pc = site base 11)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 8) 8 = true) :
    let p := address (s.readReg64 .x0) 8
    Executes base [readAt base 44 p 8] s
      (writeAtSite base 12 s .x5 (s.mem.read64 p)) := by
  dsimp only
  apply stepAt base s _ ⟨11, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

theorem load_18 (base : Address) (s : State) (pc : s.pc = site base 18)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 16) 8 = true) :
    let p := address (s.readReg64 .x0) 16
    Executes base [readAt base 72 p 8] s
      (writeAtSite base 19 s .x5 (s.mem.read64 p)) := by
  dsimp only
  apply stepAt base s _ ⟨18, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

theorem load_25 (base : Address) (s : State) (pc : s.pc = site base 25)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 24) 1 = true) :
    let p := address (s.readReg64 .x0) 24
    Executes base [readAt base 100 p 1] s
      (writeAtSite base 26 s .x5 ((s.mem.read8 p).zeroExtend 64)) := by
  dsimp only
  apply stepAt base s _ ⟨25, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 24#64) 1 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

theorem load_32 (base : Address) (s : State) (pc : s.pc = site base 32)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 0) 8 = true) :
    let p := address (s.readReg64 .x0) 0
    Executes base [readAt base 128 p 8] s
      (writeAtSite base 33 s .x5 (s.mem.read64 p)) := by
  dsimp only
  apply stepAt base s _ ⟨32, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

theorem load_39 (base : Address) (s : State) (pc : s.pc = site base 39)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (address (s.readReg64 .x0) 8) 2 = true) :
    let p := address (s.readReg64 .x0) 8
    Executes base [readAt base 156 p 2] s
      (writeAtSite base 40 s .x5 ((s.mem.read16 p).zeroExtend 64)) := by
  dsimp only
  apply stepAt base s _ ⟨39, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, pcAdvance, writeAtSite,
      show s.mem.canRead (s.readReg64 .x0 + 8#64) 2 = true from readable,
      address, BitVec.zeroExtend, BitVec.truncate]
    all_goals simp_all [address]
  · simp [observe, instructions, pc, evalAddrMode, site, readAt, event, address]

theorem move_1 (base : Address) (s : State) (pc : s.pc = site base 1)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 4] s (writeAtSite base 2 s .x4 0x0) := by
  apply stepAt base s _ ⟨1, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_5 (base : Address) (s : State) (pc : s.pc = site base 5)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 20] s (writeAtSite base 6 s .x6 0x1330) := by
  apply stepAt base s _ ⟨5, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_6 (base : Address) (s : State) (pc : s.pc = site base 6)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x1330#64) :
    Executes base [event base 24] s (writeAtSite base 7 s .x6 0x7061330) := by
  apply stepAt base s _ ⟨6, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_7 (base : Address) (s : State) (pc : s.pc = site base 7)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x7061330#64) :
    Executes base [event base 28] s (writeAtSite base 8 s .x6 0x862a07061330) := by
  apply stepAt base s _ ⟨7, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_8 (base : Address) (s : State) (pc : s.pc = site base 8)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x862a07061330#64) :
    Executes base [event base 32] s (writeAtSite base 9 s .x6 0xce48862a07061330) := by
  apply stepAt base s _ ⟨8, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_12 (base : Address) (s : State) (pc : s.pc = site base 12)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 48] s (writeAtSite base 13 s .x6 0x23d) := by
  apply stepAt base s _ ⟨12, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_13 (base : Address) (s : State) (pc : s.pc = site base 13)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x23d#64) :
    Executes base [event base 52] s (writeAtSite base 14 s .x6 0x601023d) := by
  apply stepAt base s _ ⟨13, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_14 (base : Address) (s : State) (pc : s.pc = site base 14)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x601023d#64) :
    Executes base [event base 56] s (writeAtSite base 15 s .x6 0x2a080601023d) := by
  apply stepAt base s _ ⟨14, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_15 (base : Address) (s : State) (pc : s.pc = site base 15)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x2a080601023d#64) :
    Executes base [event base 60] s (writeAtSite base 16 s .x6 0x48862a080601023d) := by
  apply stepAt base s _ ⟨15, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_19 (base : Address) (s : State) (pc : s.pc = site base 19)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 76] s (writeAtSite base 20 s .x6 0x3dce) := by
  apply stepAt base s _ ⟨19, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_20 (base : Address) (s : State) (pc : s.pc = site base 20)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x3dce#64) :
    Executes base [event base 80] s (writeAtSite base 21 s .x6 0x1033dce) := by
  apply stepAt base s _ ⟨20, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_21 (base : Address) (s : State) (pc : s.pc = site base 21)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x1033dce#64) :
    Executes base [event base 84] s (writeAtSite base 22 s .x6 0x30701033dce) := by
  apply stepAt base s _ ⟨21, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_22 (base : Address) (s : State) (pc : s.pc = site base 22)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x30701033dce#64) :
    Executes base [event base 88] s (writeAtSite base 23 s .x6 0x42030701033dce) := by
  apply stepAt base s _ ⟨22, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_33 (base : Address) (s : State) (pc : s.pc = site base 33)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 132] s (writeAtSite base 34 s .x6 0x530) := by
  apply stepAt base s _ ⟨33, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_34 (base : Address) (s : State) (pc : s.pc = site base 34)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x530#64) :
    Executes base [event base 136] s (writeAtSite base 35 s .x6 0x3060530) := by
  apply stepAt base s _ ⟨34, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_35 (base : Address) (s : State) (pc : s.pc = site base 35)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x3060530#64) :
    Executes base [event base 140] s (writeAtSite base 36 s .x6 0x652b03060530) := by
  apply stepAt base s _ ⟨35, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_36 (base : Address) (s : State) (pc : s.pc = site base 36)
    (img : HasImage base s.mem) (live : s.status = .Running) (previous : s.readReg64 .x6 = 0x652b03060530#64) :
    Executes base [event base 144] s (writeAtSite base 37 s .x6 0x370652b03060530) := by
  apply stepAt base s _ ⟨36, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance, previous]
  · simp [observe, instructions, pc, site, event]

theorem move_28 (base : Address) (s : State) (pc : s.pc = site base 28)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 112] s (writeAtSite base 29 s .x4 0x1) := by
  apply stepAt base s _ ⟨28, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem move_42 (base : Address) (s : State) (pc : s.pc = site base 42)
    (img : HasImage base s.mem) (live : s.status = .Running)  :
    Executes base [event base 168] s (writeAtSite base 43 s .x4 0x2) := by
  apply stepAt base s _ ⟨42, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, execMoveWide, writeAtSite,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

theorem test_2 (base : Address) (s : State) (pc : s.pc = site base 2)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x3
    let rhs : Word := 89
    Executes base [event base 8, event base 12] s
      (comparedAt base (if lhs ≠ rhs then 30 else 4) s lhs rhs) := by
  let lhs := s.readReg64 .x3
  let rhs : Word := 89
  let a := comparedAt base 3 s lhs rhs
  have ea : one base ⟨2, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 3 + 108#64 = site base 30 := by unfold site address; bv_omega
  have eb : one base ⟨3, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 30 else 4) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 3 + 108#64)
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

theorem test_9 (base : Address) (s : State) (pc : s.pc = site base 9)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 36, event base 40] s
      (comparedAt base (if lhs ≠ rhs then 43 else 11) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 10 s lhs rhs
  have ea : one base ⟨9, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 10 + 132#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨10, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 11) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 10 + 132#64)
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

theorem test_16 (base : Address) (s : State) (pc : s.pc = site base 16)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 64, event base 68] s
      (comparedAt base (if lhs ≠ rhs then 43 else 18) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 17 s lhs rhs
  have ea : one base ⟨16, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 17 + 104#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨17, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 18) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 17 + 104#64)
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

theorem test_23 (base : Address) (s : State) (pc : s.pc = site base 23)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 92, event base 96] s
      (comparedAt base (if lhs ≠ rhs then 43 else 25) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 24 s lhs rhs
  have ea : one base ⟨23, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 24 + 76#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨24, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 25) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 24 + 76#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 25) := by
      change a.setPC (site base 24 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨23, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨24, by decide⟩ img live rfl eb rfl)

theorem test_26 (base : Address) (s : State) (pc : s.pc = site base 26)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := 4
    Executes base [event base 104, event base 108] s
      (comparedAt base (if lhs ≠ rhs then 43 else 28) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := 4
  let a := comparedAt base 27 s lhs rhs
  have ea : one base ⟨26, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 27 + 64#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨27, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 28) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 27 + 64#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 28) := by
      change a.setPC (site base 27 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨26, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨27, by decide⟩ img live rfl eb rfl)

theorem test_30 (base : Address) (s : State) (pc : s.pc = site base 30)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x3
    let rhs : Word := 42
    Executes base [event base 120, event base 124] s
      (comparedAt base (if lhs ≠ rhs then 43 else 32) s lhs rhs) := by
  let lhs := s.readReg64 .x3
  let rhs : Word := 42
  let a := comparedAt base 31 s lhs rhs
  have ea : one base ⟨30, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 31 + 48#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨31, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 32) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 31 + 48#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 32) := by
      change a.setPC (site base 31 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨30, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨31, by decide⟩ img live rfl eb rfl)

theorem test_37 (base : Address) (s : State) (pc : s.pc = site base 37)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := s.readReg64 .x6
    Executes base [event base 148, event base 152] s
      (comparedAt base (if lhs ≠ rhs then 43 else 39) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := s.readReg64 .x6
  let a := comparedAt base 38 s lhs rhs
  have ea : one base ⟨37, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      shiftVal, shift64, cmpFlags, comparedAt, lhs, rhs, evalAddSub, State.readReg, State.writeReg, writeZero,
      checkRegSPAligned, State.setPState, State.setPC, State.advancePC, a, pc, pcAdvance]
  have dest : site base 38 + 20#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨38, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 39) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 38 + 20#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 39) := by
      change a.setPC (site base 38 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨37, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨38, by decide⟩ img live rfl eb rfl)

theorem test_40 (base : Address) (s : State) (pc : s.pc = site base 40)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    let lhs := s.readReg64 .x5
    let rhs : Word := 33
    Executes base [event base 160, event base 164] s
      (comparedAt base (if lhs ≠ rhs then 43 else 42) s lhs rhs) := by
  let lhs := s.readReg64 .x5
  let rhs : Word := 33
  let a := comparedAt base 41 s lhs rhs
  have ea : one base ⟨40, by decide⟩ s = a := by
    change ((s.writeReg64 .xzr (AddWithCarry64 lhs (~~~rhs) true).1).setPState
      (cmpFlags lhs rhs)).advancePC = a
    rw [writeZero]
    change ((s.setPState (cmpFlags lhs rhs)).setPC (s.pc + 4#64)) = a
    rw [pc, pcAdvance]
    rfl
  have dest : site base 41 + 8#64 = site base 43 := by unfold site address; bv_omega
  have eb : one base ⟨41, by decide⟩ a =
      comparedAt base (if lhs ≠ rhs then 43 else 42) s lhs rhs := by
    change (if ConditionHolds .NE (cmpFlags lhs rhs) then a.setPC (site base 41 + 8#64)
      else a.advancePC) = _
    rw [branchFor, dest]
    have advance : a.advancePC = a.setPC (site base 42) := by
      change a.setPC (site base 41 + 4#64) = _
      rw [pcAdvance]
    rw [advance]
    by_cases equal : lhs = rhs <;> simp [equal, a, comparedAt, State.setPC]
  exact join (stepAt base s a ⟨40, by decide⟩ img live pc ea
    (by simp [observe, instructions, pc, site, event]))
    (stepAt base a _ ⟨41, by decide⟩ img live rfl eb rfl)

theorem pJump (base : Address) (s : State) (pc : s.pc = site base 29)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [event base 116] s (s.setPC (site base 43)) := by
  apply stepAt base s _ ⟨29, by decide⟩ img live pc
  · change s.setPC (s.pc + 56#64) = _
    rw [pc, show site base 29 + 56#64 = site base 43 by unfold site address; bv_omega]
  · simp [observe, instructions, pc, site, event]


theorem packAppend {n : Nat} (high : BitVec n) (low : BitVec 8) :
    (high ++ low).setWidth 64 = ((high.setWidth 64) <<< 8) ||| low.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlo : i < 8
  · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, show ¬ 8 ≤ i by omega]
  · have step : i - 8 < 64 := by omega
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, step, show 8 ≤ i by omega]

theorem packRead64 (m : Memory) (p : Address) :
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

theorem packRead32 (m : Memory) (p : Address) :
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

theorem packRead16 (m : Memory) (p : Address) :
    pack (slice m.read8 p 2) = (m.read16 p).zeroExtend 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, Memory.read16, byte, BitVec.add_assoc, BitVec.zeroExtend]
  generalize m.read8 (p + 1#64) = b1
  generalize m.read8 p = b0
  repeat rw [← packAppend]
  try rfl

theorem packRead8 (m : Memory) (p : Address) :
    pack (slice m.read8 p 1) = (m.read8 p).zeroExtend 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  simp [pack, slice, byte]

theorem resultKind (bs : List UInt8) :
    (reference bs).2 = 0 ∨ (reference bs).2 = 1 ∨ (reference bs).2 = 2 := by
  rw [reference_correct, routeValue]
  cases route bs <;> decide

theorem storeFrame (base : Address) (i : Nat) (s : State) (r : Reg) (v : Word)
    (scratch : r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6) : Frame s (writeAtSite base i s r v) := by
  rcases scratch with rfl | rfl | rfl | rfl <;> refine ⟨?_, rfl⟩ <;>
    intro i z th f g six <;>
    simp [writeAtSite, State.setPC, State.writeReg64, RegFile.read, RegFile.write, th, f, g, six]

theorem compareFrame (base : Address) (i : Nat) (s : State) (a b : Word) :
    Frame s (comparedAt base i s a b) :=
  ⟨fun _ _ _ _ _ _ => rfl, rfl⟩

theorem jumpFrame (base : Address) (i : Nat) (s : State) :
    Frame s (s.setPC (site base i)) :=
  ⟨fun _ _ _ _ _ _ => rfl, rfl⟩

theorem keep_reg {s t : State} (f : Frame s t) (i : BitVec 5)
    (z : i ≠ 0#5) (th : i ≠ 3#5) (fou : i ≠ 4#5) (fiv : i ≠ 5#5) (six : i ≠ 6#5) :
    t.regs.read i = s.regs.read i := f.1 i z th fou fiv six

end Quic.CertSpki.ARM64
