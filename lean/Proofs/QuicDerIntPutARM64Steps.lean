import Expected.QuicDerIntPutARM64Baseline
import Proofs.QuicDerIntPutReference
import Proofs.QuicDerIntPutBaseline

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.DerIntPut.ARM64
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
  | 1 | 22 => s.mem.canRead (r64 s .x0) 1 = true
  | 9 | 23 => s.mem.canWrite (r64 s .x1) 1 = true
  | 13 => s.mem.canWrite (use .x1 2 s) 1 = true
  | 15 | 18 => s.mem.canWrite (use .x1 1 s) 1 = true
  | 21 => s.mem.canWrite (r64 s .x2) 8 = true
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun j => s.setPC (site base j)
  let write := fun r w => (s.writeReg64 r w).setPC (site base (i+1))
  let flags := fun f => (s.setPState f).setPC (site base (i+1))
  let branch := fun b j => if b = true then atSite j else atSite (i+1)
  let load := write .x4 ((s.mem.read8 (r64 s .x0)).zeroExtend 64)
  let store := fun off r => (s.setMem (s.mem.write8 (use .x1 off s) ((r64 s r).setWidth 8))).setPC
    (site base (i+1))
  match i with
  | 0 => write .x3 32
  | 1 | 22 => load
  | 2 => flags (compare64 (r64 s .x3) 1)
  | 3 => branch (ConditionHolds .EQ s.pstate) 8
  | 4 => branch (r32 s .x4 != 0) 8
  | 5 | 24 => write .x0 (r64 s .x0 + 1)
  | 6 | 26 => write .x3 (r64 s .x3 - 1)
  | 7 => atSite 1
  | 8 => write .x5 2
  | 9 | 23 => store 0 (if i = 9 then .x5 else .x4)
  | 10 => write .x5 (r64 s .x3)
  | 11 => flags (compare32 (r32 s .x4) 128)
  | 12 => branch (ConditionHolds .CC s.pstate) 18
  | 13 => store 2 .xzr
  | 14 => write .x5 (r64 s .x5 + 1)
  | 15 | 18 => store 1 .x5
  | 16 => write .x1 (r64 s .x1 + 3)
  | 17 => atSite 20
  | 19 => write .x1 (r64 s .x1 + 2)
  | 20 => write .x5 (r64 s .x5 + 2)
  | 21 => (s.setMem (s.mem.write64 (r64 s .x2) (r64 s .x5))).setPC (site base 22)
  | 25 => write .x1 (r64 s .x1 + 1)
  | 27 => branch (r64 s .x3 != 0) 22
  | 28 => write .x0 0
  | 29 => s.setPC (r64 s .lr)
  | _ => s

def observation (base : Address) (s : State) (i : Nat) : Access :=
  let off := 4 * i
  match i with
  | 1 | 22 => readAt base off (r64 s .x0) 1
  | 9 | 23 => writeAt base off (r64 s .x1) 1
  | 13 => writeAt base off (use .x1 2 s) 1
  | 15 | 18 => writeAt base off (use .x1 1 s) 1
  | 21 => writeAt base off (r64 s .x2) 8
  | _ => event base off

theorem evalScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) :
    one base i s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 30 at valid
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [one, instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_mk] at *
  all_goals
    simp [allowed, use, r64, address] at grant
  all_goals
    simp [Program.evalInst, execInstWithSvc, execLdr, execMoveWide, execAddSubImm,
      execAddSubShift, execLogicalImm, execLogicalShift, evalLogical, evalAddSub,
      shiftVal, shift64, shift32, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, pc, pcAdvance, compare64, compare32,
      r32, r64, use, address, grant, AddWithCarry64, AddWithCarry32, BitVec.sub_eq_add_neg]
  all_goals simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_comm, State.readReg64, State.readReg32]
  all_goals
    have p3 : 20#64 + site base 3 = site base 8 := by unfold site address; bv_omega
    have p4 : 16#64 + site base 4 = site base 8 := by unfold site address; bv_omega
    have p7 : 18446744073709551592#64 + site base 7 = site base 1 := by unfold site address; bv_omega
    have p12 : 24#64 + site base 12 = site base 18 := by unfold site address; bv_omega
    have p17 : 12#64 + site base 17 = site base 20 := by unfold site address; bv_omega
    have p27 : 18446744073709551596#64 + site base 27 = site base 22 := by unfold site address; bv_omega
    have arith (a : BitVec 64) : 1#64 + (18446744073709551614#64 + a) =
        18446744073709551615#64 + a := by bv_omega
    have z (v : BitVec 32) : v.setWidth 64 = 0#64 ↔ v = 0#32 := by bv_omega
    simp [p3, p4, p7, p12, p17, p27, arith, z]


theorem observedScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) :
    observe (instructions[i.val]'(by exact i.isLt)) s = observation base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 30 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observe, observation, instructions, evalAddrMode, pc, site, address,
    readAt, writeAt, event, r64, use]

theorem executesScalar (base : Address) (s : State) (i : Nat) (hi : i < 30)
    (pc : s.pc = site base i) (grant : allowed s i)
    (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [observation base s i] s (scalar base s i) :=
  stepAt base s _ ⟨i, hi⟩ img live pc (evalScalar base s ⟨i, hi⟩ pc grant)
    (observedScalar base s ⟨i, hi⟩ pc)

end Quic.DerIntPut.ARM64
