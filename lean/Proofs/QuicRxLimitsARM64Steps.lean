import Expected.QuicRxLimitsARM64Baseline

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.RxLimits.ARM64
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

def compare (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

abbrev reg (s : State) (r : Reg) := s.readReg64 r

def use (r : Reg) (off : Nat) (s : State) : Address := address (reg s r) off

def grant (s : State) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (use .x2 0 s) 8 = true
  | 4 => s.mem.canRead (use .x2 8 s) 8 = true
  | 5 => s.mem.canRead (use .x0 328 s) 8 = true
  | 8 => s.mem.canRead (use .x0 320 s) 8 = true
  | 16 => s.mem.canRead (use .x0 336 s) 8 = true
  | 22 => s.mem.canRead (use .x1 2136 s) 8 = true
  | 25 => s.mem.canRead (use .x1 2128 s) 8 = true
  | 28 => s.mem.canWrite (use .x0 320 s) 8 = true
  | 29 => s.mem.canWrite (use .x1 2136 s) 8 = true
  | 32 => s.mem.canWrite (use .x0 328 s) 8 = true
  | 37 => s.mem.canWrite (use .x3 0 s) 8 = true
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun j => s.setPC (site base j)
  let write := fun r v => (s.writeReg64 r v).setPC (site base (i+1))
  let flags := fun f => (s.setPState f).setPC (site base (i+1))
  let branch := fun test j => if test = true then atSite j else atSite (i+1)
  let load := fun a off r => write r (s.mem.read64 (use a off s))
  let store := fun a off r => (s.setMem (s.mem.write64 (use a off s) (reg s r))).setPC (site base (i+1))
  match i with
  | 0 => load .x2 0 .x4
  | 1 => write .x5 0x4000000000000000
  | 2 => flags (compare (reg s .x4) (reg s .x5))
  | 3 => branch (ConditionHolds .CS s.pstate) 34
  | 4 => load .x2 8 .x5
  | 5 => load .x0 328 .x6
  | 6 | 12 => flags (compare (reg s .x4) (reg s .x6))
  | 7 => branch (ConditionHolds .HI s.pstate) 36
  | 8 => load .x0 320 .x7
  | 9 => branch (reg s .x5 == 0) 16
  | 10 => flags (AddWithCarry64 (reg s .x6) 1 false).2
  | 11 => branch (ConditionHolds .EQ s.pstate) 14
  | 13 => branch (ConditionHolds .NE s.pstate) 36
  | 14 | 19 => flags (compare (reg s .x4) (reg s .x7))
  | 15 => branch (ConditionHolds .CC s.pstate) 36
  | 16 => load .x0 336 .x8
  | 17 => flags (compare (reg s .x4) (reg s .x8))
  | 18 => branch (ConditionHolds .HI s.pstate) 34
  | 20 => branch (ConditionHolds .LS s.pstate) 30
  | 21 => write .x7 (reg s .x4 - reg s .x7)
  | 22 => load .x1 2136 .x8
  | 23 =>
    let sum := AddWithCarry64 (reg s .x7) (reg s .x8) false
    ((s.writeReg64 .x7 (reg s .x8 + reg s .x7)).setPState sum.2).setPC (site base (i+1))
  | 24 => branch (ConditionHolds .CS s.pstate) 34
  | 25 => load .x1 2128 .x8
  | 26 => flags (compare (reg s .x7) (reg s .x8))
  | 27 => branch (ConditionHolds .HI s.pstate) 34
  | 28 => store .x0 320 .x4
  | 29 => store .x1 2136 .x7
  | 30 => write .x7 0
  | 31 => branch (reg s .x5 == 0) 37
  | 32 => store .x0 328 .x4
  | 33 | 35 => atSite 37
  | 34 => write .x7 3
  | 36 => write .x7 6
  | 37 => store .x3 0 .x7
  | 38 => write .x0 0
  | 39 => s.setPC (reg s .lr)
  | _ => s

theorem pc_next (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem resultSub (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
    BitVec.add_comm, BitVec.add_assoc] <;> bv_omega

private theorem resultAdd (a b : Word) : (AddWithCarry64 a b false).1 = b + a := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem scalar_correct (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (granted : grant s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 40 at hi
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructions, scalar, grant, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.val_mk] at *
  all_goals try simp [use, address] at granted
  all_goals try simp [Program.evalInst, execInstWithSvc, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
    State.setPC, State.readReg, pc, pc_next, compare, use, address, granted]
  all_goals try (split <;> first | rfl | congr 1 <;> unfold site address <;> bv_omega)
  all_goals try (congr 1 <;> unfold site address <;> bv_omega)
  all_goals try (unfold site address; bv_omega)
  all_goals first | rw [resultSub] | rw [resultAdd]

end Quic.RxLimits.ARM64
