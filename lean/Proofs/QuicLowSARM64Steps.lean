import Expected.QuicLowSARM64Baseline
import Proofs.QuicLowSArithmetic
import Proofs.QuicLowSBaseline

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.LowS.ARM64
open Arm64
open Quic.Baseline (Address)

def instructions : List Instr :=
  [.ldp .W64 false .x2 .x3 (.Offset .x0 0),
   .ldp .W64 false .x4 .x5 (.Offset .x0 16),
   .dataProc1 .W64 .REV .x2 .x2,
   .dataProc1 .W64 .REV .x3 .x3,
   .dataProc1 .W64 .REV .x4 .x4,
   .dataProc1 .W64 .REV .x5 .x5,
   .logicalShift .W64 .ORR .x6 .x2 .x3 .LSL 0,
   .logicalShift .W64 .ORR .x6 .x6 .x4 .LSL 0,
   .logicalShift .W64 .ORR .x6 .x6 .x5 .LSL 0,
   .cbz .W64 false .x6 208,
   .moveWide .W64 .MOVZ .x6 0xffff 0,
   .moveWide .W64 .MOVK .x6 0xffff 16,
   .moveWide .W64 .MOVK .x6 0xffff 32,
   .moveWide .W64 .MOVK .x6 0x7fff 48,
   .moveWide .W64 .MOVN .x7 0x0 0,
   .moveWide .W64 .MOVZ .x8 0x501d 0,
   .moveWide .W64 .MOVK .x8 0x57a4 16,
   .moveWide .W64 .MOVK .x8 0x6e73 32,
   .moveWide .W64 .MOVK .x8 0x5d57 48,
   .moveWide .W64 .MOVZ .x9 0x20a0 0,
   .moveWide .W64 .MOVK .x9 0x681b 16,
   .moveWide .W64 .MOVK .x9 0x2f46 32,
   .moveWide .W64 .MOVK .x9 0xdfe9 48,
   .addSubShift .W64 .SUBS .xzr .x2 .x6 .LSL 0,
   .bCond .HI 40,
   .bCond .CC 136,
   .addSubShift .W64 .SUBS .xzr .x3 .x7 .LSL 0,
   .bCond .HI 28,
   .bCond .CC 124,
   .addSubShift .W64 .SUBS .xzr .x4 .x8 .LSL 0,
   .bCond .HI 16,
   .bCond .CC 112,
   .addSubShift .W64 .SUBS .xzr .x5 .x9 .LSL 0,
   .bCond .LS 104,
   .moveWide .W64 .MOVZ .x9 0x4141 0,
   .moveWide .W64 .MOVK .x9 0xd036 16,
   .moveWide .W64 .MOVK .x9 0x5e8c 32,
   .moveWide .W64 .MOVK .x9 0xbfd2 48,
   .moveWide .W64 .MOVZ .x8 0xa03b 0,
   .moveWide .W64 .MOVK .x8 0xaf48 16,
   .moveWide .W64 .MOVK .x8 0xdce6 32,
   .moveWide .W64 .MOVK .x8 0xbaae 48,
   .moveWide .W64 .MOVN .x7 0x1 0,
   .moveWide .W64 .MOVN .x6 0x0 0,
   .addSubShift .W64 .SUBS .x5 .x9 .x5 .LSL 0,
   .addSubCarry .W64 .SUBS .x4 .x8 .x4,
   .addSubCarry .W64 .SUBS .x3 .x7 .x3,
   .addSubCarry .W64 .SUBS .x2 .x6 .x2,
   .bCond .CC 52,
   .logicalShift .W64 .ORR .x6 .x2 .x3 .LSL 0,
   .logicalShift .W64 .ORR .x6 .x6 .x4 .LSL 0,
   .logicalShift .W64 .ORR .x6 .x6 .x5 .LSL 0,
   .cbz .W64 false .x6 36,
   .dataProc1 .W64 .REV .x2 .x2,
   .dataProc1 .W64 .REV .x3 .x3,
   .dataProc1 .W64 .REV .x4 .x4,
   .dataProc1 .W64 .REV .x5 .x5,
   .stp .W64 .x2 .x3 (.Offset .x0 0),
   .stp .W64 .x4 .x5 (.Offset .x0 16),
   .moveWide .W64 .MOVZ .x0 0x0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 0x2 0,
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

abbrev Word := BitVec 64

def compare64 (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

def r64 (s : State) (r : Reg) : Word := s.readReg64 r

def allowed (s : State) (i : Nat) : Prop :=
  let p := r64 s .x0
  match i with
  | 0 => s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8#64) 8 = true
  | 1 => s.mem.canRead (p + 16#64) 8 = true ∧ s.mem.canRead (p + 24#64) 8 = true
  | 57 => s.mem.canWrite p 8 = true ∧ s.mem.canWrite (p + 8#64) 8 = true
  | 58 => s.mem.canWrite (p + 16#64) 8 = true ∧ s.mem.canWrite (p + 24#64) 8 = true
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let next := site base (i + 1)
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let branch := fun b j => s.setPC (if b then site base j else next)
  let p := r64 s .x0
  match i with
  | 0 => ((s.writeReg64 .x2 (s.mem.read64 (p + 0))).writeReg64 .x3 (s.mem.read64 (p + 8#64))).setPC next
  | 1 => ((s.writeReg64 .x4 (s.mem.read64 (p + 16#64))).writeReg64 .x5 (s.mem.read64 (p + 24#64))).setPC next
  | 2 => write .x2 (rev64 (r64 s .x2))
  | 3 => write .x3 (rev64 (r64 s .x3))
  | 4 => write .x4 (rev64 (r64 s .x4))
  | 5 => write .x5 (rev64 (r64 s .x5))
  | 6 => write .x6 (r64 s .x2 ||| r64 s .x3)
  | 7 => write .x6 (r64 s .x6 ||| r64 s .x4)
  | 8 => write .x6 (r64 s .x6 ||| r64 s .x5)
  | 9 => branch (r64 s .x6 == 0) 61
  | 10 => write .x6 0xffff
  | 11 => write .x6 (r64 s .x6 &&& 0xffffffff0000ffff ||| 0xffff0000)
  | 12 => write .x6 (r64 s .x6 &&& 0xffff0000ffffffff ||| 0xffff00000000)
  | 13 => write .x6 (r64 s .x6 &&& 0xffffffffffff ||| 0x7fff000000000000)
  | 14 => write .x7 0xffffffffffffffff
  | 15 => write .x8 0x501d
  | 16 => write .x8 (r64 s .x8 &&& 0xffffffff0000ffff ||| 0x57a40000)
  | 17 => write .x8 (r64 s .x8 &&& 0xffff0000ffffffff ||| 0x6e7300000000)
  | 18 => write .x8 (r64 s .x8 &&& 0xffffffffffff ||| 0x5d57000000000000)
  | 19 => write .x9 0x20a0
  | 20 => write .x9 (r64 s .x9 &&& 0xffffffff0000ffff ||| 0x681b0000)
  | 21 => write .x9 (r64 s .x9 &&& 0xffff0000ffffffff ||| 0x2f4600000000)
  | 22 => write .x9 (r64 s .x9 &&& 0xffffffffffff ||| 0xdfe9000000000000)
  | 23 => flags (compare64 (r64 s .x2) (r64 s .x6))
  | 24 => branch (ConditionHolds .HI s.pstate) 34
  | 25 => branch (ConditionHolds .CC s.pstate) 59
  | 26 => flags (compare64 (r64 s .x3) (r64 s .x7))
  | 27 => branch (ConditionHolds .HI s.pstate) 34
  | 28 => branch (ConditionHolds .CC s.pstate) 59
  | 29 => flags (compare64 (r64 s .x4) (r64 s .x8))
  | 30 => branch (ConditionHolds .HI s.pstate) 34
  | 31 => branch (ConditionHolds .CC s.pstate) 59
  | 32 => flags (compare64 (r64 s .x5) (r64 s .x9))
  | 33 => branch (ConditionHolds .LS s.pstate) 59
  | 34 => write .x9 0x4141
  | 35 => write .x9 (r64 s .x9 &&& 0xffffffff0000ffff ||| 0xd0360000)
  | 36 => write .x9 (r64 s .x9 &&& 0xffff0000ffffffff ||| 0x5e8c00000000)
  | 37 => write .x9 (r64 s .x9 &&& 0xffffffffffff ||| 0xbfd2000000000000)
  | 38 => write .x8 0xa03b
  | 39 => write .x8 (r64 s .x8 &&& 0xffffffff0000ffff ||| 0xaf480000)
  | 40 => write .x8 (r64 s .x8 &&& 0xffff0000ffffffff ||| 0xdce600000000)
  | 41 => write .x8 (r64 s .x8 &&& 0xffffffffffff ||| 0xbaae000000000000)
  | 42 => write .x7 0xfffffffffffffffe
  | 43 => write .x6 0xffffffffffffffff
  | 44 => let (result, flags) := AddWithCarry64 (r64 s .x9) (~~~r64 s .x5) true
      ((s.writeReg64 .x5 result).setPState flags).setPC next
  | 45 => let (result, flags) := AddWithCarry64 (r64 s .x8) (~~~r64 s .x4) s.pstate.c
      ((s.writeReg64 .x4 result).setPState flags).setPC next
  | 46 => let (result, flags) := AddWithCarry64 (r64 s .x7) (~~~r64 s .x3) s.pstate.c
      ((s.writeReg64 .x3 result).setPState flags).setPC next
  | 47 => let (result, flags) := AddWithCarry64 (r64 s .x6) (~~~r64 s .x2) s.pstate.c
      ((s.writeReg64 .x2 result).setPState flags).setPC next
  | 48 => branch (ConditionHolds .CC s.pstate) 61
  | 49 => write .x6 (r64 s .x2 ||| r64 s .x3)
  | 50 => write .x6 (r64 s .x6 ||| r64 s .x4)
  | 51 => write .x6 (r64 s .x6 ||| r64 s .x5)
  | 52 => branch (r64 s .x6 == 0) 61
  | 53 => write .x2 (rev64 (r64 s .x2))
  | 54 => write .x3 (rev64 (r64 s .x3))
  | 55 => write .x4 (rev64 (r64 s .x4))
  | 56 => write .x5 (rev64 (r64 s .x5))
  | 57 => (s.setMem ((s.mem.write64 (p + 0) (r64 s .x2)).write64 (p + 8#64) (r64 s .x3))).setPC next
  | 58 => (s.setMem ((s.mem.write64 (p + 16#64) (r64 s .x4)).write64 (p + 24#64) (r64 s .x5))).setPC next
  | 59 => write .x0 0x0
  | 60 => s.setPC (r64 s .lr)
  | 61 => write .x0 0x2
  | 62 => s.setPC (r64 s .lr)
  | _ => s

private theorem branchAddress (base : Address) (i k j : Nat) (hj : 4*i + k = 4*j) :
    site base i + BitVec.ofNat 64 k = site base j := by
  unfold site address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hj]

private theorem plus24 (x : Word) : x + 16#64 + 8#64 = x + 24#64 := by bv_omega

theorem evalScalar (base : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) :
    one base i s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 63 at valid
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [one, instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_mk] at *
  all_goals
    simp only [allowed, r64] at grant

  all_goals try (obtain ⟨grant1, grant2⟩ := grant; simp [Program.evalInst, execInstWithSvc, execLdp, execStp, execMoveWide,
      execDataProc1, execAddSubShift, execAddSubCarry, execLogicalShift,
      evalLogical, evalAddSub, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, r64, pc, pcAdvance, compare64, plus24, grant1, grant2])
  all_goals
    try simp [Program.evalInst, execInstWithSvc, execLdp, execStp, execMoveWide,
      execDataProc1, execAddSubShift, execAddSubCarry, execLogicalShift,
      evalLogical, evalAddSub, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setMem,
      State.setPC, State.readReg, r64, pc, pcAdvance, compare64]
  all_goals try (split <;> first | rfl | congr 1 <;> unfold site address <;> bv_omega)
  all_goals try (congr 1 <;> unfold site address <;> bv_omega)

end Quic.LowS.ARM64
