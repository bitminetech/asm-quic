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

def branchOffset : Instr → Address
  | .bCond _ offset | .cbz _ _ _ offset => offset
  | _ => 4

def destination : Instr → Reg
  | .ldr _ _ _ rd _ | .addSubImm _ _ rd _ _ _ | .addSubShift _ _ rd _ _ _ _
  | .moveWide _ _ rd _ _ | .bitfield _ _ rd _ _ _ | .logicalImm _ _ rd _ _
  | .logicalShift _ _ rd _ _ _ _ | .dataProc3 _ _ rd _ _ _ => rd
  | _ => .xzr

structure InstructionEffect (s t : State) (i : Instr) : Prop where
  frame : Frame s t
  preserved : ∀ r, r ≠ destination i → t.readReg64 r = s.readReg64 r
  control : t.status = .Running → t.pc = s.pc + 4 ∨ t.pc = s.pc + branchOffset i

private theorem writeOther (s : State) (rd r : Reg) (v : Address)
    (h : r ≠ rd) : (s.writeReg64 rd v).readReg64 r = s.readReg64 r := by
  cases rd <;> cases r <;> try contradiction <;> try rfl
  rename_i target source
  have different : source ≠ target := by
    intro equality
    exact h (congrArg Reg.gpr equality)
  change (if (source == 31#5) then 0 else
    (if (target == 31#5) then s.regs else s.regs.write target v).read source) =
    if (source == 31#5) then 0 else s.regs.read source
  by_cases nz : (target == 31#5) = true
  · rw [if_pos nz]
  · rw [if_neg nz]
    simp only [RegFile.read, RegFile.write, if_neg different]

  all_goals rfl
private theorem writeEffect (s : State) (i : Instr) (rd : Reg) (v : Address) (ps : Option PState)
    (h : scratch rd = true) (target : destination i = rd) :
    InstructionEffect s ((match ps with
      | some p => (s.writeReg64 rd v).setPState p
      | none => s.writeReg64 rd v).advancePC) i := by
  refine ⟨frameWrite s rd v ps h, ?_, ?_⟩
  · intro r diff
    rw [target] at diff
    cases r <;> cases ps <;> exact writeOther s rd _ v diff
  · intro _
    cases rd <;> cases ps <;> exact Or.inl rfl

private theorem pcEffect (s : State) (i : Instr) (delta : Address)
    (deltaCase : delta = 4 ∨ delta = branchOffset i) :
    InstructionEffect s (s.setPC (s.pc + delta)) i := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_, fun _ => ?_⟩
  · intro r _
    cases r <;> rfl
  · rcases deltaCase with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem faultEffect (s : State) (i : Instr) (msg : String) :
    InstructionEffect s (s.setStatus (.Exception msg)) i := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro r _
    cases r <;> rfl
  · intro running
    cases running

set_option maxHeartbeats 1800000

theorem ordinaryEffect (p : Program) (i : Instr) (s : State)
    (h : frameInstruction i = true) (ordinary : ∀ r, i ≠ .ret r) :
    InstructionEffect s (p.evalInst i s) i := by
  cases i
  all_goals try (change false = true at h; contradiction)
  case addSubImm w op rd rn imm shift =>
    cases w <;> first | contradiction | exact writeEffect s _ rd _ _ h rfl
  case addSubShift w op rd rn rm shift amount =>
    cases w <;> first | contradiction | exact writeEffect s _ rd _ _ h rfl
  case logicalImm w op rd rn mask =>
    cases w <;> cases op <;> first | contradiction | exact writeEffect s _ rd _ none h rfl
  case logicalShift w op rd rn rm shift amount =>
    cases w <;> first | contradiction | exact writeEffect s _ rd _ _ h rfl
  case moveWide w op rd imm hw =>
    cases w <;> first | contradiction | exact writeEffect s _ rd _ none h rfl
  case bitfield w op rd rn immr imms =>
    cases w <;> cases op <;> first | contradiction | exact writeEffect s _ rd _ none h rfl
  case dataProc3 w op rd rn rm ra =>
    cases w <;> cases op <;> first | contradiction | exact writeEffect s _ rd _ none h rfl
  case bCond =>
    simp only [Program.evalInst, execInstWithSvc]
    split
    · exact pcEffect s _ _ (Or.inr rfl)
    · exact pcEffect s _ 4 (Or.inl rfl)
  case cbz w nz rt off =>
    simp only [Program.evalInst, execInstWithSvc]
    generalize (if nz then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) = selected
    split
    · exact pcEffect s _ _ (Or.inr rfl)
    · exact pcEffect s _ 4 (Or.inl rfl)
  case ret r =>
    exact (ordinary r rfl).elim
  case ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;> cases addr
    all_goals try (change false = true at h; contradiction)
    rename_i b off
    cases b
    all_goals try (change false = true at h; contradiction)
    simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      evalAddrMode]
    change InstructionEffect s (if _ then s.setStatus _ else (s.writeReg64 rt _).advancePC) _
    split
    · exact faultEffect s _ _
    · apply writeEffect s _ rt _ none h
      rfl
  case str sz rt addr =>
    cases sz <;> cases rt <;> cases addr
    all_goals try (change false = true at h; contradiction)
    rename_i b off
    cases b
    all_goals try (change false = true at h; contradiction)
    simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      evalAddrMode]
    change InstructionEffect s (if _ then s.setStatus _ else (s.setMem _).advancePC) _
    split
    · exact faultEffect s _ _
    · refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_, fun _ => Or.inl rfl⟩
      intro r _
      cases r <;> rfl

end Quic.Layout.ARM64
