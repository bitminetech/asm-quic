import Expected.QuicAlpnLibp2pARM64Baseline
import Std.Tactic.BVDecide

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.AlpnLibp2p.ARM64
open Arm64
open Quic.Baseline (Address)

private abbrev Word := BitVec 64


def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ (.gpr 7) 0 0,
   .addSubImm .W64 .SUBS .xzr .x3 4 false,
   .bCond .CC 172,
   .moveWide .W64 .MOVZ .x4 65535 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .HI 160,
   .ldr .W32 .B8 false .x4 (.Offset .x0 0),
   .ldr .W32 .B8 false .x5 (.Offset .x0 1),
   .bitfield .W64 .UBFM .x4 .x4 56 55,
   .logicalShift .W64 .ORR .x4 .x4 .x5 .LSL 0,
   .addSubImm .W64 .SUB .x3 .x3 2 false,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .NE 132,
   .addSubImm .W64 .ADD .x0 .x0 2 false,
   .ldr .W32 .B8 false .x4 (.Offset .x0 0),
   .cbz .W64 false .x4 120,
   .addSubImm .W64 .ADD .x0 .x0 1 false,
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CC 104,
   .addSubImm .W64 .SUBS .xzr .x4 6 false,
   .bCond .NE 80,
   .ldr .W32 .B8 false .x5 (.Offset .x0 0),
   .addSubImm .W32 .SUBS .xzr .x5 108 false,
   .bCond .NE 68,
   .ldr .W32 .B8 false .x5 (.Offset .x0 1),
   .addSubImm .W32 .SUBS .xzr .x5 105 false,
   .bCond .NE 56,
   .ldr .W32 .B8 false .x5 (.Offset .x0 2),
   .addSubImm .W32 .SUBS .xzr .x5 98 false,
   .bCond .NE 44,
   .ldr .W32 .B8 false .x5 (.Offset .x0 3),
   .addSubImm .W32 .SUBS .xzr .x5 112 false,
   .bCond .NE 32,
   .ldr .W32 .B8 false .x5 (.Offset .x0 4),
   .addSubImm .W32 .SUBS .xzr .x5 50 false,
   .bCond .NE 20,
   .ldr .W32 .B8 false .x5 (.Offset .x0 5),
   .addSubImm .W32 .SUBS .xzr .x5 112 false,
   .bCond .NE 8,
   .moveWide .W64 .MOVZ (.gpr 7) 1 0,
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .addSubShift .W64 .SUB .x3 .x3 .x4 .LSL 0,
   .cbz .W64 true .x3 (-116),
   .b 8,
   .moveWide .W64 .MOVZ (.gpr 7) 0 0,
   .str .X64 (.gpr 7) (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def one (base : Address) (i : Fin words.length) (s : State) : State :=
  (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s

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

def compare (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

def r64 (s : State) (r : Reg) : Word := s.readReg64 r

def r7 : Reg := .gpr 7

def use (r : Reg) (offset : Nat) (s : State) : Address :=
  address (r64 s r) offset

def allowed (s : State) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (use .x1 0 s) 8 = true
  | 7 | 15 => s.mem.canRead (use .x0 0 s) 1 = true
  | 8 => s.mem.canRead (use .x0 1 s) 1 = true
  | 23 => s.mem.canRead (use .x0 0 s) 1 = true
  | 26 => s.mem.canRead (use .x0 1 s) 1 = true
  | 29 => s.mem.canRead (use .x0 2 s) 1 = true
  | 32 => s.mem.canRead (use .x0 3 s) 1 = true
  | 35 => s.mem.canRead (use .x0 4 s) 1 = true
  | 38 => s.mem.canRead (use .x0 5 s) 1 = true
  | 47 => s.mem.canWrite (use .x2 0 s) 8 = true
  | _ => True

def compare32 (a b : BitVec 32) : PState := (AddWithCarry32 a (~~~b) true).2

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun j => s.setPC (site base j)
  let write := fun r w => (s.writeReg64 r w).setPC (site base (i+1))
  let flags := fun f => (s.setPState f).setPC (site base (i+1))
  let branch := fun b dst => if b = true then atSite dst else atSite (i+1)
  let read := fun off r => write r ((s.mem.read8 (use .x0 off s)).zeroExtend 64)
  match i with
  | 0 => write .x3 (s.mem.read64 (use .x1 0 s))
  | 1 | 46 => write r7 0
  | 2 => flags (compare (r64 s .x3) 4)
  | 3 => branch (ConditionHolds .CC s.pstate) 46
  | 4 => write .x4 65535
  | 5 | 12 | 19 => flags (compare (r64 s .x3) (r64 s .x4))
  | 6 => branch (ConditionHolds .HI s.pstate) 46
  | 7 | 15 => read 0 .x4
  | 8 => read 1 .x5
  | 9 => write .x4 (r64 s .x4 <<< 8)
  | 10 => write .x4 (r64 s .x4 ||| r64 s .x5)
  | 11 => write .x3 (r64 s .x3 - 2)
  | 13 => branch (ConditionHolds .NE s.pstate) 46
  | 14 => write .x0 (use .x0 2 s)
  | 16 => branch (r64 s .x4 == 0) 46
  | 17 => write .x0 (use .x0 1 s)
  | 18 => write .x3 (r64 s .x3 - 1)
  | 20 => branch (ConditionHolds .CC s.pstate) 46
  | 21 => flags (compare (r64 s .x4) 6)
  | 22 | 25 | 28 | 31 | 34 | 37 | 40 => branch (ConditionHolds .NE s.pstate) 42
  | 23 => read 0 .x5
  | 24 => flags (compare32 (s.readReg32 .x5) 108)
  | 26 => read 1 .x5
  | 27 => flags (compare32 (s.readReg32 .x5) 105)
  | 29 => read 2 .x5
  | 30 => flags (compare32 (s.readReg32 .x5) 98)
  | 32 => read 3 .x5
  | 33 => flags (compare32 (s.readReg32 .x5) 112)
  | 35 => read 4 .x5
  | 36 => flags (compare32 (s.readReg32 .x5) 50)
  | 38 => read 5 .x5
  | 39 => flags (compare32 (s.readReg32 .x5) 112)
  | 41 => write r7 1
  | 42 => write .x0 (r64 s .x0 + r64 s .x4)
  | 43 => write .x3 (r64 s .x3 - r64 s .x4)
  | 44 => branch (r64 s .x3 != 0) 15
  | 45 => atSite 47
  | 47 => (s.setMem (s.mem.write64 (use .x2 0 s) (r64 s r7))).setPC (site base 48)
  | 48 => write .x0 0
  | 49 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) :
    one base i s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 50 at valid
  have siteIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases siteIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [one, instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_mk] at *
  all_goals
    simp [allowed, use, r64, address] at grant
  all_goals
    simp [Program.evalInst, execInstWithSvc, execLdr, execMoveWide, execAddSubImm,
      execAddSubShift, execLogicalShift, evalLogical, evalAddSub, execBitfield,
      shiftVal, shift64, shift32, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, pc, pcAdvance, compare, r64, r7, use, address, grant,
      AddWithCarry64, AddWithCarry32, BitVec.sub_eq_add_neg]
  all_goals try (simp [site, address, BitVec.add_assoc])
  all_goals try (simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_comm])
  all_goals try congr 1
  all_goals try unfold evalBitfield
  all_goals try (rw [← BitVec.add_assoc]; rfl)
  all_goals simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_add,
    BitVec.setWidth_setWidth_of_le, BitVec.neg_eq_not_add, BitVec.add_comm,
    BitVec.add_assoc]
  all_goals bv_omega

end Quic.AlpnLibp2p.ARM64
