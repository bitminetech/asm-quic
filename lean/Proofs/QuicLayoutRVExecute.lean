import Proofs.QuicLayoutRVTrace

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word patchWord storeAt

def outcome (c : Context) : Outcome :=
  evaluate (key c).configExtent (key c).outputExtent (byteAt c c.configPtr)

structure Correct (s : State) (t : RAMMachine) (answer : Outcome) : Prop where
  result : Arg.a0.read t = some (BitVec.ofNat 64 (status answer))
  mem : t.mem = finalMemory s.context s.machine answer
  pc : t.regs.get? .PC = some s.context.continuation
  frame : ControlsAgree s.context.entry t

private theorem outTest (c : Context) :
    (if Test.below.taken (BitVec.ofNat 64 (readWord (byteAt c c.extentPtr) 8)) 32 then 286 else 12) =
      if (key c).outputExtent < resultSize then 286 else 12 := by
  simp only [Test.taken, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (mappedWord_bound c c.extentPtr 8)]
  rfl

private theorem inTest (c : Context) :
    (if Test.below.taken (BitVec.ofNat 64 (readWord (byteAt c c.extentPtr) 0)) 192 then 290 else 24) =
      if (key c).configExtent < configPrefix then 290 else 24 := by
  simp only [Test.taken, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (mappedWord_bound c c.extentPtr 0)]
  rfl

private theorem accepted {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : resultSize ≤ (key entry.context).outputExtent)
    {s : RAMMachine} (ready : AtSite entry.context s 228) (regs : live64 entry.context s)
    (mem : s.mem = entry.machine.mem) (ok : valid (cfg entry.context)) :
    ∃ t, Fetched s (successTrace entry.context) t ∧
      Correct entry t (.layout (calculate (cfg entry.context))) := by
  obtain ⟨u, first, stores, before, computedRegs⟩ := compute h s ready regs ok
  obtain ⟨v, second, finish, writes⟩ := publish h room u stores computedRegs (before.trans mem)
  obtain ⟨t, ret, returned⟩ := okExit h v finish
  exact ⟨t, first.thenReturn (second.thenReturn ret), returned.result,
    returned.mem.trans writes, returned.pc, returned.frame.1⟩

theorem replay {entry : State} {load : Load .linuxRV} (h : Entry load entry) :
    ∃ t, Fetched entry.machine (canonicalTrace entry.context) t ∧
      Correct entry t (outcome entry.context) := by
  let c := entry.context
  obtain ⟨a, first, endA, memA, configA, extentA, outputA⟩ := outExtentStage h
  rw [outTest] at endA
  unfold canonicalTrace outcome evaluate
  by_cases short : (key c).outputExtent < resultSize
  · rw [if_pos short] at endA
    rw [if_pos short, if_pos short]
    obtain ⟨t, ret, done⟩ := smallExit h a endA
    exact ⟨t, first.thenReturn ret, done.result, done.mem.trans memA, done.pc, done.frame.1⟩
  rw [if_neg short] at endA
  rw [if_neg short, if_neg short]
  obtain ⟨b, second, endB, memB, configB, outputB⟩ := inExtentStage h endA configA extentA outputA
  rw [inTest] at endB
  by_cases small : (key c).configExtent < configPrefix
  · rw [if_pos small] at endB
    rw [if_pos small, if_pos small]
    obtain ⟨t, ret, done⟩ := invalidExit h b endB
    exact ⟨t, first.thenReturn (second.thenReturn ret), done.result,
      done.mem.trans (memB.trans memA), done.pc, done.frame.1⟩
  rw [if_neg small] at endB
  rw [if_neg small, if_neg small]
  obtain ⟨d, third, memD, yes, no⟩ :=
    validation_run h (Nat.le_of_not_gt small) b endB ⟨configB,outputB⟩
  have unchanged := memD.trans (memB.trans memA)
  change ∃ t, Fetched entry.machine (extentTrace c true ++ (extentTrace c false ++
      (checksTrace c ++ if valid (cfg c) then successTrace c else [plain c 85, plain c 86]))) t ∧
    Correct entry t (if valid (cfg c) then Outcome.layout (calculate (cfg c)) else Outcome.invalid)
  by_cases ok : valid (cfg c)
  · rw [if_pos ok, if_pos ok]
    obtain ⟨t, last, result⟩ := accepted h (Nat.le_of_not_gt short) (yes ok).1 (yes ok).2 unchanged ok
    exact ⟨t, first.thenReturn (second.thenReturn (third.thenReturn last)), result⟩
  · rw [if_neg ok, if_neg ok]
    obtain ⟨t, ret, done⟩ := invalidExit h d (no ok)
    exact ⟨t, first.thenReturn (second.thenReturn (third.thenReturn ret)), done.result,
      done.mem.trans unchanged, done.pc, done.frame.1⟩

end Quic.Layout.RISCV64
