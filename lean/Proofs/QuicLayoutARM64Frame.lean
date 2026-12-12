import Expected.QuicLayoutARM64

namespace Quic.Layout.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192

def scratch : Reg → Bool
  | .gpr n => n.toNat < 18
  | .xzr => true
  | .sp => false

def frameInstruction : Instr → Bool
  | .ldr .W64 .X64 false rt (.Offset (.gpr _) _) => scratch rt
  | .str .X64 (.gpr _) (.Offset (.gpr _) _) => true
  | .addSubImm .W64 _ rd _ _ _ | .addSubShift .W64 _ rd _ _ _ _
  | .moveWide .W64 _ rd _ _
  | .bitfield .W64 .UBFM rd _ _ _
  | .logicalImm .W64 .AND rd _ _
  | .logicalShift .W64 _ rd _ _ _ _
  | .dataProc3 .W64 .MADD rd _ _ _ => scratch rd
  | .bCond _ _ | .cbz .W64 _ (.gpr _) _ | .ret (.gpr 30) => true
  | _ => false

theorem frameDecoded :
    words.all (fun word => ((decode word).map frameInstruction).getD false) = true := by
  decide +kernel

def core (s : State) : State := {ambient s with status := .Running}

structure Frame (s t : State) : Prop where
  core : core t = core s
  protectedRegs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r

private theorem writeScratch (s : State) (rd : Reg) (v : Address) (h : scratch rd = true) :
    Frame s (s.writeReg64 rd v) := by
  cases rd with
  | sp => simp [scratch] at h
  | xzr => exact ⟨rfl, fun _ _ => rfl⟩
  | gpr n =>
    have small : n.toNat < 18 := of_decide_eq_true h
    refine ⟨rfl, ?_⟩
    intro r large
    have different : r ≠ n := by intro eq; rw [eq] at large; omega
    have not31 : n ≠ 31 := by intro eq; rw [eq] at small; contradiction
    have notZ : (n == 31#5) = false := by simpa only [beq_eq_false_iff_ne] using not31
    simp only [State.writeReg64, notZ, Bool.false_eq_true, if_false, RegFile.read, RegFile.write, if_neg different]

theorem Frame.refl (s : State) : Frame s s := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans {s t u : State} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.core.trans a.core, fun r h => (b.protectedRegs r h).trans (a.protectedRegs r h)⟩

private theorem frameWrite (s : State) (rd : Reg) (v : Address) (ps : Option PState)
    (h : scratch rd = true) :
    Frame s ((match ps with
      | some p => (s.writeReg64 rd v).setPState p
      | none => s.writeReg64 rd v).advancePC) := by
  apply (writeScratch s rd v h).trans
  cases ps <;> exact ⟨rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 1800000

theorem frameStep (p : Program) (i : Instr) (s : State)
    (h : frameInstruction i = true) : Frame s (p.evalInst i s) := by
  cases i
  all_goals try (change false = true at h; contradiction)
  case addSubImm w op rd rn imm shift =>
    cases w <;> first | contradiction | exact frameWrite s rd _ _ h
  case addSubShift w op rd rn rm shift amount =>
    cases w <;> first | contradiction | exact frameWrite s rd _ _ h
  case logicalImm w op rd rn mask =>
    cases w <;> cases op <;> first | contradiction | exact frameWrite s rd _ none h
  case logicalShift w op rd rn rm shift amount =>
    cases w <;> first | contradiction | exact frameWrite s rd _ _ h
  case moveWide w op rd imm hw =>
    cases w <;> first | contradiction | exact frameWrite s rd _ none h
  case bitfield w op rd rn immr imms =>
    cases w <;> cases op <;> first | contradiction | exact frameWrite s rd _ none h
  case dataProc3 w op rd rn rm ra =>
    cases w <;> cases op <;> first | contradiction | exact frameWrite s rd _ none h
  case bCond =>
    simp only [Program.evalInst, execInstWithSvc]
    split <;> exact ⟨rfl, fun _ _ => rfl⟩
  case cbz w nz rt off =>
    simp only [Program.evalInst, execInstWithSvc]
    change Frame s (if (if nz then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then _ else _)
    generalize (if nz then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) = selected
    split <;> exact ⟨rfl, fun _ _ => rfl⟩
  case ret =>
    exact ⟨rfl, fun _ _ => rfl⟩
  case ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;> cases addr
    all_goals try (change false = true at h; contradiction)
    rename_i b off
    cases b
    all_goals try (change false = true at h; contradiction)
    simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      evalAddrMode]
    change Frame s (if _ then s.setStatus _ else (s.writeReg64 rt _).advancePC)
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact frameWrite s rt _ none h
  case str sz rt addr =>
    cases sz <;> cases rt <;> cases addr
    all_goals try (change false = true at h; contradiction)
    rename_i b off
    cases b
    all_goals try (change false = true at h; contradiction)
    simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      evalAddrMode]
    change Frame s (if _ then s.setStatus _ else (s.setMem _).advancePC)
    split <;> exact ⟨rfl, fun _ _ => rfl⟩

end Quic.Layout.ARM64
