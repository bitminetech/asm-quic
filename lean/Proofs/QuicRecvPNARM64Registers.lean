import Proofs.QuicRecvPNARM64Fetch

namespace Quic.RecvPN.ARM64

open Arm64

def dormant (s : State) : State :=
  { s with regs := default, pc := 0, sp := 0, pstate := default, mem := default, status := .Running }

def KeepsDormant (s t : State) : Prop :=
  t.regs.read 18 = s.regs.read 18 ∧ t.regs.read 31 = s.regs.read 31 ∧ dormant t = dormant s

theorem KeepsDormant.refl (s : State) : KeepsDormant s s := ⟨rfl, rfl, rfl⟩

theorem KeepsDormant.trans {s t u : State} (first : KeepsDormant s t)
    (last : KeepsDormant t u) : KeepsDormant s u :=
  ⟨last.1.trans first.1, last.2.1.trans first.2.1, last.2.2.trans first.2.2⟩

def SafeWriteback : AddrMode → Prop
  | .PreIndex r _ | .PostIndex r _ => r ≠ .gpr 18
  | _ => True

instance (a : AddrMode) : Decidable (SafeWriteback a) := by
  cases a <;> unfold SafeWriteback <;> infer_instance

def ScalarFrame : Instr → Prop
  | .ldr _ _ _ r a => r ≠ .gpr 18 ∧ SafeWriteback a
  | .str _ _ a => SafeWriteback a
  | .ldp _ _ r t a => r ≠ .gpr 18 ∧ t ≠ .gpr 18 ∧ SafeWriteback a
  | .stp _ _ _ a => SafeWriteback a
  | .addSubImm _ _ r _ _ _ | .addSubShift _ _ r _ _ _ _
  | .logicalShift _ _ r _ _ _ _ | .moveWide _ _ r _ _ => r ≠ .gpr 18
  | .b _ | .bl _ | .bCond _ _ | .ret _ | .cbz _ _ _ _ => True
  | _ => False

instance (i : Instr) : Decidable (ScalarFrame i) := by
  cases i <;> unfold ScalarFrame <;> infer_instance

private theorem regKeeps (s : State) (r : Reg) (v : Word) (good : r ≠ .gpr 18) :
    KeepsDormant s (s.writeReg64 r v) := by
  cases r with
  | gpr n =>
    have ne : (18 : BitVec 5) ≠ n := by
      intro eq
      apply good
      rw [← eq]
    refine ⟨?_, ?_, rfl⟩
    · change (18#5 : BitVec 5) ≠ n at ne
      simp [State.writeReg64, RegFile.read, RegFile.write]
      split
      · rfl
      · simp [ne]
    · simp [State.writeReg64, RegFile.read, RegFile.write]
      split
      · rfl
      · rename_i n31
        simp [Ne.symm n31]
  | sp => exact ⟨rfl, rfl, rfl⟩
  | xzr => exact ⟨rfl, rfl, rfl⟩

private theorem widthKeeps (s : State) (r : Reg) (w : Width) (v : Word) (good : r ≠ .gpr 18) :
    KeepsDormant s (s.writeReg w r v) := by
  cases w
  · exact regKeeps s r _ good
  · exact regKeeps s r _ good

private theorem modeKeeps (s t : State) (mode : AddrMode) (good : SafeWriteback mode) :
    KeepsDormant t (match (evalAddrMode s mode).2 with
      | some (r, v) => t.writeReg64 r v
      | none => t) := by
  cases mode <;> first | exact KeepsDormant.refl t | exact regKeeps t _ _ good

private theorem pcKeeps (s : State) (pc : Word) : KeepsDormant s (s.setPC pc) := ⟨rfl, rfl, rfl⟩
private theorem advanceKeeps (s : State) : KeepsDormant s s.advancePC := ⟨rfl, rfl, rfl⟩
private theorem memKeeps (s : State) (mem : Memory) : KeepsDormant s (s.setMem mem) := ⟨rfl, rfl, rfl⟩
private theorem flagsKeep (s : State) (flags : PState) : KeepsDormant s (s.setPState flags) := ⟨rfl, rfl, rfl⟩
private theorem statusKeeps (s : State) (status : ExecStatus) : KeepsDormant s (s.setStatus status) :=
  ⟨rfl, rfl, rfl⟩

theorem scalarKeepsDormant (p : Program) (i : Instr) (s : State) (allowed : ScalarFrame i) :
    KeepsDormant s (p.evalInst i s) := by
  cases i <;> simp only [ScalarFrame] at allowed <;> try contradiction
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execLdp, execStp,
      execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide]
  case ldr w size sign r mode =>
    split
    · exact statusKeeps _ _
    · split
      · exact statusKeeps _ _
      · exact (modeKeeps s s mode allowed.2).trans
          ((widthKeeps _ r w _ allowed.1).trans (advanceKeeps _))
  case str size r mode =>
    split
    · exact statusKeeps _ _
    · split
      · exact statusKeeps _ _
      · exact (memKeeps _ _).trans ((modeKeeps s _ mode allowed).trans (advanceKeeps _))
  case ldp w sign r t mode =>
    repeat' first
    | exact statusKeeps _ _
    | exact (modeKeeps s s mode allowed.2.2).trans
        ((widthKeeps _ r _ _ allowed.1).trans
          ((widthKeeps _ t _ _ allowed.2.1).trans (advanceKeeps _)))
    | split
  case stp w r t mode =>
    repeat' first
    | exact statusKeeps _ _
    | exact (memKeeps _ _).trans ((modeKeeps s _ mode allowed).trans (advanceKeeps _))
    | split
  case addSubImm | addSubShift | logicalShift =>
    split <;> first
    | exact ((widthKeeps _ _ _ _ allowed).trans (flagsKeep _ _)).trans (advanceKeeps _)
    | exact (widthKeeps _ _ _ _ allowed).trans (advanceKeeps _)
  case moveWide => exact (widthKeeps _ _ _ _ allowed).trans (advanceKeeps _)
  case b | ret => exact pcKeeps _ _
  case bl => exact (regKeeps _ _ _ (by decide)).trans (pcKeeps _ _)
  case bCond | cbz =>
    repeat' first | exact pcKeeps _ _ | exact advanceKeeps _ | split

end Quic.RecvPN.ARM64
