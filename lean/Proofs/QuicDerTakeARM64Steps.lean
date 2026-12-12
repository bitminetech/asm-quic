import Expected.QuicDerTakeARM64Baseline
import Proofs.QuicDerTakeReference
import Proofs.QuicDerTakeBaseline

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.DerTake.ARM64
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
  | 1 => s.mem.canRead (use .x2 0 s) 8 = true
  | 10 => s.mem.canRead (use .x1 0 s) 8 = true
  | 5 => s.mem.canRead (use .x0 0 s) 1 = true
  | 13 => s.mem.canRead (use .x0 1 s) 1 = true
  | 23 | 31 => s.mem.canRead (use .x0 2 s) 1 = true
  | 25 => s.mem.canRead (use .x0 3 s) 1 = true
  | 38 => s.mem.canWrite (use .x2 0 s) 8 = true
  | 39 => s.mem.canWrite (use .x2 8 s) 8 = true
  | 40 => s.mem.canWrite (use .x2 16 s) 8 = true
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun j => s.setPC (site base j)
  let write := fun r w => (s.writeReg64 r w).setPC (site base (i+1))
  let flags := fun f => (s.setPState f).setPC (site base (i+1))
  let branch := fun b j => if b = true then atSite j else atSite (i+1)
  let load := fun off r => write r ((s.mem.read8 (use .x0 off s)).zeroExtend 64)
  let store := fun off r => (s.setMem (s.mem.write64 (use .x2 off s) (r64 s r))).setPC (site base (i+1))
  match i with
  | 0 => write .x9 (r64 s .x3)
  | 1 => write .x3 (s.mem.read64 (use .x2 0 s))
  | 2 => write .x2 (r64 s .x9)
  | 3 => flags (compare64 (r64 s .x3) 2)
  | 4 => branch (ConditionHolds .CC s.pstate) 43
  | 5 => load 0 .x4
  | 6 => branch (r32 s .x4 == 0) 43
  | 7 => write .x5 ((r32 s .x4 &&& 31).zeroExtend 64)
  | 8 => flags (compare32 (r32 s .x5) 31)
  | 9 => branch (ConditionHolds .EQ s.pstate) 43
  | 10 => write .x8 (s.mem.read64 (use .x1 0 s))
  | 11 => flags (compare64 (r64 s .x4) (r64 s .x8))
  | 12 => branch (ConditionHolds .NE s.pstate) 43
  | 13 => load 1 .x5
  | 14 => write .x6 2
  | 15 => flags (compare32 (r32 s .x5) 128)
  | 16 => branch (ConditionHolds .CC s.pstate) 35
  | 17 => flags (compare32 (r32 s .x5) 129)
  | 18 => branch (ConditionHolds .EQ s.pstate) 29
  | 19 => flags (compare32 (r32 s .x5) 130)
  | 20 => branch (ConditionHolds .NE s.pstate) 43
  | 21 => flags (compare64 (r64 s .x3) 4)
  | 22 => branch (ConditionHolds .CC s.pstate) 43
  | 23 => load 2 .x5
  | 24 => branch (r32 s .x5 == 0) 43
  | 25 => load 3 .x7
  | 26 => write .x5 ((r32 s .x7 ||| (r32 s .x5 <<< 8)).zeroExtend 64)
  | 27 => write .x6 4
  | 28 => atSite 35
  | 29 => flags (compare64 (r64 s .x3) 3)
  | 30 => branch (ConditionHolds .CC s.pstate) 43
  | 31 => load 2 .x5
  | 32 => flags (compare32 (r32 s .x5) 128)
  | 33 => branch (ConditionHolds .CC s.pstate) 43
  | 34 => write .x6 3
  | 35 => write .x7 (r64 s .x6 + r64 s .x5)
  | 36 => flags (compare64 (r64 s .x7) (r64 s .x3))
  | 37 => branch (ConditionHolds .HI s.pstate) 43
  | 38 => store 0 .x4
  | 39 => store 8 .x6
  | 40 => store 16 .x7
  | 41 => write .x0 0
  | 42 | 44 => s.setPC (r64 s .lr)
  | 43 => write .x0 2
  | _ => s


private theorem branchAddress (base : Address) (i k j : Nat) (hj : 4*i + k = 4*j) :
    site base i + BitVec.ofNat 64 k = site base j := by
  unfold site address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hj]

theorem evalScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) :
    one base i s = scalar base s i.val := by
  have zero (a : BitVec 32) : a.setWidth 64 = 0#64 ↔ a = 0#32 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hm : a.toNat < 2^64 := by have := a.isLt; omega
    rw [Nat.mod_eq_of_lt hm]
  obtain ⟨i, valid⟩ := i
  change i < 45 at valid
  have siteIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 := by omega
  rcases siteIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [one, instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_mk] at *
  all_goals
    simp [allowed, use, r64, count, address] at grant
  all_goals
    simp [Program.evalInst, execInstWithSvc, execLdr, execMoveWide, execAddSubImm,
      execAddSubShift, execLogicalImm, execLogicalShift, evalLogical, evalAddSub,
      shiftVal, shift64, shift32, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, pc, pcAdvance, compare64, compare32,
      r32, r64, use, count, address, grant, zero, AddWithCarry64]
  all_goals try (apply branchAddress; decide)
  all_goals try (split <;> first | rfl | congr 1 <;> unfold site address <;> bv_omega)
  all_goals congr 1
  all_goals simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_comm, State.readReg64]

end Quic.DerTake.ARM64
