import Expected.QuicTPIntARM64StageBridge
import Proofs.QuicTPIntARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def bridgeInst : Fin 4 → Instr
  | ⟨0, _⟩ => .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0
  | ⟨1, _⟩ => .ldr .W64 .X64 false .x1 (.Offset .sp 24)
  | ⟨2, _⟩ => .logicalShift .W64 .ORR .x1 .xzr (.gpr 19) .LSL 0
  | _ => .addSubImm .W64 .ADD .x1 .sp 0 false

private theorem bridgeDecoded : ∀ bridge : Fin 4,
    decode words[bridgeStart bridge]! = some (bridgeInst bridge) := by decide +kernel

private theorem loadLength (p : Program) (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 24) 8 = true) :
    p.evalInst (bridgeInst 1) s =
      (s.writeReg64 .x1 (s.mem.read64 (s.sp + 24))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + 24) 8) then _ else _) = _
  rw [readable]
  rfl

private theorem addZero (p : Program) (s : State) (reg : Reg) :
    p.evalInst (.addSubImm .W64 .ADD reg .sp 0 false) s =
      (s.writeReg64 reg s.sp).advancePC := by
  change (s.writeReg64 reg (AddWithCarry64 s.sp 0 false).1).advancePC = _
  have sum : (AddWithCarry64 s.sp 0 false).1 = s.sp := by
    change (0#65 + (0#65 + s.sp.setWidth 65)).setWidth 64 = s.sp
    bv_omega
  rw [sum]

private theorem moveArg (p : Program) (s : State) (r : BitVec 5) :
    p.evalInst (.logicalShift .W64 .ORR .x1 .xzr (.gpr r) .LSL 0) s =
      (s.writeReg64 .x1 (ptr s r)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.readReg64, ptr]

theorem stage_bridge_equal : StageBridgeExpected := by
  intro base bridge s image pc live ready
  let q := (s.writeReg64 .x1 (stageArgument bridge s)).advancePC
  let t := if bridge = 0 then (q.writeReg64 .x0 s.sp).advancePC else q
  have fetch : (program base).fetchMem s.mem s.pc = some (bridgeInst bridge) := by
    have bound : ∀ b : Fin 4, bridgeStart b < words.length := by decide +kernel
    have index := bound bridge
    rw [pc, fetch_equal.2.1 base _ ⟨_, index⟩ image]
    have decoded := bridgeDecoded bridge
    rwa [getElem!_pos words (bridgeStart bridge) index] at decoded
  have distinct : bridge = 0 ∨ bridge = 1 ∨ bridge = 2 ∨ bridge = 3 := by
    have allValues : ∀ b : Fin 4, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide +kernel
    exact allValues bridge
  have evaluated : (program base).evalInst (bridgeInst bridge) s = q := by
    rcases distinct with rfl | rfl | rfl | rfl
    · exact moveArg _ _ 20
    · obtain ⟨aligned, access⟩ := ready rfl
      exact loadLength _ _ aligned access
    · exact moveArg _ _ 19
    · exact addZero _ _ _
  have tail : Fetched base q (if bridge = 0 then [⟨addr base 16, [], []⟩] else []) t := by
    by_cases first : bridge = 0
    · have pc' : q.pc = addr base 16 := by
        subst bridge
        simp [q, pc, addr, bridgeStart, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
      have fetched := fetch_equal.2.1 base _ ⟨16, by decide⟩ image
      have decoded : decode words[16] = some (.addSubImm .W64 .ADD .x0 .sp 0 false) := by decide +kernel
      have step : (program base).fetchMem q.mem q.pc = some (.addSubImm .W64 .ADD .x0 .sp 0 false) := by
        rw [pc']
        exact fetched.trans decoded
      have ev : (program base).evalInst (.addSubImm .W64 .ADD .x0 .sp 0 false) q = t := by
        rw [addZero]
        simp only [t, if_pos first]
        rfl
      have walk : Fetched base q [observe q (.addSubImm .W64 .ADD .x0 .sp 0 false)] t :=
        .next live step (ev.symm ▸ Fetched.done t)
      simpa [first, observe, pc'] using walk
    · simpa only [if_neg first, t] using Fetched.done (base := base) q
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have walk := Fetched.next live fetch (evaluated.symm ▸ tail)
    rcases distinct with rfl | rfl | rfl | rfl <;>
      simpa [bridgeTrace, bridgeInst, observe, pc, State.readReg64] using walk
  · rcases distinct with rfl | rfl | rfl | rfl <;>
      simp [t, q, pc, bridgeStart, bridgeEnd, addr, State.advancePC,
        State.writeReg64, State.setPC, BitVec.add_assoc]
  · dsimp only [t]; split <;> exact live
  · dsimp only [t]; split <;> rfl
  · dsimp only [t]; split <;> rfl
  · dsimp only [t]; split <;> rfl
  · dsimp only [t]; split <;> rfl
  · intro i hi
    have h0 : i ≠ 0#5 := by bv_omega
    have h1 : i ≠ 1#5 := by bv_omega
    dsimp only [t]
    split <;> simp [q, ptr, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, h0, h1]

end Quic.TPInt.ARM64
