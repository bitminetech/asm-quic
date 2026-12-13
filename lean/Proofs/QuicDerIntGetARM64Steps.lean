import Expected.QuicDerIntGetARM64Baseline
import Std.Tactic.BVDecide

set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.DerIntGet.ARM64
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

def compare64 (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

def compare32 (a b : BitVec 32) : PState := (AddWithCarry32 a (~~~b) true).2

def r32 (s : State) (r : Reg) : BitVec 32 := s.readReg32 r

def r64 (s : State) (r : Reg) : Word := s.readReg64 r

def use (r : Reg) (offset : Nat) (s : State) : Address :=
  address (r64 s r) offset

def allowed (s : State) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (use .x1 16 s) 8 = true
  | 3 => s.mem.canRead (use .x1 24 s) 8 = true
  | 6 => s.mem.canRead (use .x1 8 s) 8 = true
  | 7 => s.mem.canRead (use .x1 0 s) 8 = true
  | 14 | 25 | 51 => s.mem.canRead (use .x0 0 s) 1 = true
  | 17 | 31 => s.mem.canRead (use .x0 1 s) 1 = true
  | 39 | 59 => s.mem.canWrite (use .x2 0 s) 8 = true
  | 47 | 52 => s.mem.canWrite (use .x3 0 s) 1 = true
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun j => s.setPC (site base j)
  let next := site base (i + 1)
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let branch := fun b j => if b = true then atSite j else atSite (i+1)
  let loadWord := fun r a => write r (s.mem.read64 a)
  let loadByte := fun r a => write r ((s.mem.read8 a).setWidth 64)
  let storeWord := fun r a => (s.setMem (s.mem.write64 a (r64 s r))).setPC next
  let storeByte := fun r a => (s.setMem (s.mem.write8 a ((r64 s r).setWidth 8))).setPC next
  match i with
  | 0 => loadWord .x9 (use .x1 16 s)
  | 1 => flags (compare64 (r64 s .x9) 8)
  | 2 => branch (ConditionHolds .CC s.pstate) 62
  | 3 => loadWord .x9 (use .x1 24 s)
  | 4 => flags (compare64 (r64 s .x9) 32)
  | 5 => branch (ConditionHolds .CC s.pstate) 62
  | 6 => loadWord .x8 (use .x1 8 s)
  | 7 => loadWord .x9 (use .x1 0 s)
  | 8 => flags (compare64 (r64 s .x8) (r64 s .x9))
  | 9 => branch (ConditionHolds .HI s.pstate) 59
  | 10 => write .x9 (r64 s .x9 - (r64 s .x8))
  | 11 => flags (compare64 (r64 s .x9) 3)
  | 12 => branch (ConditionHolds .CC s.pstate) 59
  | 13 => write .x0 (r64 s .x0 + (r64 s .x8))
  | 14 => loadByte .x10 (use .x0 0 s)
  | 15 => flags (compare64 (r64 s .x10) 2)
  | 16 => branch (ConditionHolds .NE s.pstate) 59
  | 17 => loadByte .x10 (use .x0 1 s)
  | 18 => branch (r64 s .x10 == 0) 59
  | 19 => flags (compare64 (r64 s .x10) 33)
  | 20 => branch (ConditionHolds .HI s.pstate) 59
  | 21 => write .x9 (r64 s .x9 - 2)
  | 22 => flags (compare64 (r64 s .x10) (r64 s .x9))
  | 23 => branch (ConditionHolds .HI s.pstate) 59
  | 24 => write .x0 (r64 s .x0 + 2)
  | 25 => loadByte .x11 (use .x0 0 s)
  | 26 => flags (compare64 (r64 s .x11) 128)
  | 27 => branch (ConditionHolds .CS s.pstate) 59
  | 28 => branch (r64 s .x11 != 0) 35
  | 29 => flags (compare64 (r64 s .x10) 1)
  | 30 => branch (ConditionHolds .EQ s.pstate) 59
  | 31 => loadByte .x11 (use .x0 1 s)
  | 32 => flags (compare64 (r64 s .x11) 128)
  | 33 => branch (ConditionHolds .CC s.pstate) 59
  | 34 => atSite 37
  | 35 => flags (compare64 (r64 s .x10) 32)
  | 36 => branch (ConditionHolds .HI s.pstate) 59
  | 37 => write .x8 (r64 s .x8 + (r64 s .x10))
  | 38 => write .x8 (r64 s .x8 + 2)
  | 39 => storeWord .x8 (use .x2 0 s)
  | 40 => flags (compare64 (r64 s .x10) 33)
  | 41 => branch (ConditionHolds .NE s.pstate) 44
  | 42 => write .x0 (r64 s .x0 + 1)
  | 43 => write .x10 (r64 s .x10 - 1)
  | 44 => write .x9 32
  | 45 => write .x9 (r64 s .x9 - (r64 s .x10))
  | 46 => branch (r64 s .x9 == 0) 51
  | 47 => storeByte .xzr (use .x3 0 s)
  | 48 => write .x3 (r64 s .x3 + 1)
  | 49 => write .x9 (r64 s .x9 - 1)
  | 50 => branch (r64 s .x9 != 0) 47
  | 51 => loadByte .x11 (use .x0 0 s)
  | 52 => storeByte .x11 (use .x3 0 s)
  | 53 => write .x0 (r64 s .x0 + 1)
  | 54 => write .x3 (r64 s .x3 + 1)
  | 55 => write .x10 (r64 s .x10 - 1)
  | 56 => branch (r64 s .x10 != 0) 51
  | 57 => write .x0 0
  | 58 => s.setPC (r64 s .lr)
  | 59 => storeWord .xzr (use .x2 0 s)
  | 60 => write .x0 0
  | 61 => s.setPC (r64 s .lr)
  | 62 => write .x0 1
  | 63 => s.setPC (r64 s .lr)
  | _ => s

def observation (base : Address) (s : State) (i : Nat) : Access :=
  let off := 4 * i
  match i with
  | 0 => readAt base off (use .x1 16 s) 8
  | 3 => readAt base off (use .x1 24 s) 8
  | 6 => readAt base off (use .x1 8 s) 8
  | 7 => readAt base off (use .x1 0 s) 8
  | 14 | 25 | 51 => readAt base off (use .x0 0 s) 1
  | 17 | 31 => readAt base off (use .x0 1 s) 1
  | 39 | 59 => writeAt base off (use .x2 0 s) 8
  | 47 | 52 => writeAt base off (use .x3 0 s) 1
  | _ => event base off

theorem evalScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) :
    one base i s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 64 at valid
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [one, instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_mk] at *
  all_goals simp [allowed, use, r64, address] at grant
  all_goals
    simp [Program.evalInst, execInstWithSvc, execLdr, execMoveWide, execAddSubImm,
      execAddSubShift, execLogicalImm, execLogicalShift, evalLogical, evalAddSub,
      shiftVal, shift64, shift32, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, pc, pcAdvance, compare64,
      r32, r64, use, address, grant, AddWithCarry64, BitVec.sub_eq_add_neg]
  all_goals
    simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_comm,
      State.readReg64, State.readReg32]
  all_goals
    try simp only [site, address, BitVec.ofNat_eq_ofNat, Nat.reduceMul]
    first | solve | bv_omega | (congr 1 <;> first | solve | bv_omega | (congr 1 <;> first | solve | bv_omega | bv_decide))

theorem observedScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) :
    observe (instructions[i.val]'(by exact i.isLt)) s = observation base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 64 at valid
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observe, observation, instructions, evalAddrMode, pc, site, address,
    readAt, writeAt, event, r64, use]

theorem executesScalar (base : Address) (s : State) (i : Nat) (hi : i < 64)
    (pc : s.pc = site base i) (grant : allowed s i)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [observation base s i] s (scalar base s i) :=
  stepAt base s _ ⟨i, hi⟩ img live pc (evalScalar base s ⟨i, hi⟩ pc grant)
    (observedScalar base s ⟨i, hi⟩ pc)

end Quic.DerIntGet.ARM64
