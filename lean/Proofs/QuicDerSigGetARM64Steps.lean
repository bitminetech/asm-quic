import Proofs.QuicDerSigGetARM64Nested

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)
open Quic.DerIntGet.ARM64 (compare64 compare32 r32 r64)

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 80) 0 ∧ write (s.sp - 80) 8
  | 2 => read (r64 s .x1) 8 8
  | 5 => read (r64 s .x1) 16 8
  | 8 => s.spAligned = true ∧ write s.sp 56 ∧ write s.sp 64
  | 9 => s.spAligned = true ∧ write s.sp 72
  | 10 => read (r64 s .x1) 0 8
  | 15 => read (r64 s .x0) 0 1
  | 18 => read (r64 s .x0) 1 1
  | 23 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 26 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 30 | 39 => s.spAligned = true ∧ read s.sp 48 8
  | 32 => s.spAligned = true ∧ write s.sp 24
  | 33 => s.spAligned = true ∧ read s.sp 56 8
  | 36 => s.spAligned = true ∧ read s.sp 72 8
  | 40 => s.spAligned = true ∧ read s.sp 16 8
  | 48 => s.spAligned = true ∧ read s.sp 64 8
  | 49 => write (r64 s .x2) 0
  | 51 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def scalar (base : Address) (s : State) (i : Nat) : State :=
  let atSite := fun n => s.setPC (address base (4*n))
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let branch := fun (cond : Bool) n => if cond then atSite n else s.setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 80
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x9 (r64 s .x1) 8
  | 3 => flags (compare64 (r64 s .x9) 8)
  | 4 => branch (ConditionHolds .CC s.pstate) 45
  | 5 => load .x9 (r64 s .x1) 16
  | 6 => flags (compare64 (r64 s .x9) 64)
  | 7 => branch (ConditionHolds .CC s.pstate) 45
  | 8 => (s.setMem (pair s.sp 56 .x0 .x2)).setPC next
  | 9 => store s.sp 72 .x3
  | 10 => load .x9 (r64 s .x1) 0
  | 11 => flags (compare64 (r64 s .x9) 8)
  | 12 => branch (ConditionHolds .CC s.pstate) 47
  | 13 => flags (compare64 (r64 s .x9) 72)
  | 14 => branch (ConditionHolds .HI s.pstate) 47
  | 15 => write .x10 ((s.mem.read8 (r64 s .x0)).zeroExtend 64)
  | 16 => flags (compare32 (r32 s .x10) 48)
  | 17 => branch (ConditionHolds .NE s.pstate) 47
  | 18 => write .x10 ((s.mem.read8 (address (r64 s .x0) 1)).zeroExtend 64)
  | 19 => write .x11 (r64 s .x9 - 2)
  | 20 => flags (compare64 (r64 s .x10) (r64 s .x11))
  | 21 => branch (ConditionHolds .NE s.pstate) 47
  | 22 => write .x10 2
  | 23 => (s.setMem (pair s.sp 16 .x9 .x10)).setPC next
  | 24 => write .x9 8
  | 25 => write .x10 32
  | 26 => (s.setMem (pair s.sp 32 .x9 .x10)).setPC next
  | 27 => write .x1 (address s.sp 16)
  | 28 => write .x2 (address s.sp 48)
  | 29 | 38 => (s.writeReg64 .lr next).setPC (base - 256)
  | 30 | 39 => load .x9 s.sp 48
  | 31 => if r64 s .x9 = 0 then atSite 47 else s.setPC next
  | 32 => store s.sp 24 .x9
  | 33 => load .x0 s.sp 56
  | 34 => write .x1 (address s.sp 16)
  | 35 => write .x2 (address s.sp 48)
  | 36 => load .x3 s.sp 72
  | 37 => write .x3 (address (r64 s .x3) 32)
  | 40 => load .x10 s.sp 16
  | 41 => flags (compare64 (r64 s .x9) (r64 s .x10))
  | 42 => branch (ConditionHolds .NE s.pstate) 47
  | 43 => write .x9 1
  | 44 => atSite 48
  | 45 => write .x0 1
  | 46 => atSite 51
  | 47 => write .x9 0
  | 48 => load .x2 s.sp 64
  | 49 => store (r64 s .x2) 0 .x9
  | 50 => write .x0 0
  | 51 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 52 => s.setPC (r64 s .lr)
  | _ => s

set_option linter.unusedSimpArgs false in
theorem scalarStable (base : Address) (s : State) (i : Nat) (hi : i < 53) :
    Stable s (scalar base s i) := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have regs {r : BitVec 5} (hr : r.toNat < 18) :
        ∀ n : BitVec 5, 18 ≤ n.toNat → n ≠ r := by
      intro n hn e
      rw [e] at hn
      omega
    refine ⟨?_, ?_⟩
    · simp only [scalar]
      first | rfl | split <;> rfl
    · intro n hn fp lr
      have h0 := regs (r := 0#5) (by decide) n hn
      have h1 := regs (r := 1#5) (by decide) n hn
      have h2 := regs (r := 2#5) (by decide) n hn
      have h3 := regs (r := 3#5) (by decide) n hn
      have h9 := regs (r := 9#5) (by decide) n hn
      have h10 := regs (r := 10#5) (by decide) n hn
      have h11 := regs (r := 11#5) (by decide) n hn
      change n ≠ 29#5 at fp
      change n ≠ 30#5 at lr
      simp [scalar, State.setPC, State.setMem, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, h0, h1, h2, h3, h9, h10, h11, fp, lr, if_false]
      try rfl
      try (split <;> rfl)

set_option linter.unusedSimpArgs false in
theorem evalScalar (base integer : Address) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    eval base integer false (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 53 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [eval, Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, compare64, compare32, r32, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try bv_omega
  all_goals apply congrArg (s.regs.write _)
  all_goals bv_omega

theorem step {base integer : Address} {s : State} (image : HasImage base s.mem)
    (i : Fin words.length) (pc : s.pc = address base (4*i.val))
    (grant : allowed s i.val) (live : s.status = .Running) :
    StableExecutes base integer [observe (instructions[i.val]'(by exact i.isLt)) s]
      s (scalar base s i.val) := by
  refine ⟨?_, scalarStable base s i (show i.val < 53 from i.isLt)⟩
  rw [← evalScalar base integer s i pc grant]
  exact .next live (fetchImage image i pc) (.stop _)

end Quic.DerSigGet.ARM64
