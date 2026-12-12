import Proofs.QuicAssignIDsARM64Setup

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
set_option maxRecDepth 4096

def flags (base : Address) (i : Nat) (s : Machine) (p : PState) : Machine :=
  advanceTo base i (s.setPState p)

theorem Ready.flags {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) (p : PState) : Ready base stop (flags base i s p) :=
  ⟨h.loaded, h.live, h.apart⟩

@[simp] theorem reg_flags (base : Address) (i : Nat) (s : Machine) (p : PState) (r : BitVec 5) :
    reg (flags base i s p) r = reg s r := rfl

theorem stepCmp {base stop : Address} {s : Machine} {i : Nat} {a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = cmp a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (flags base (i+1) s (compareFlags (reg s a) (reg s b))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, cmp, idle, pc]
  · rw [op, cmpEffect]
    exact advance base i _ pc

theorem stepMinusOne {base stop : Address} {s : Machine} {i : Nat} {a : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = minusOne a)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (flags base (i+1) s (AddWithCarry64 (reg s a) 1 false).2) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, minusOne, idle, pc]
  · rw [op, minusOneEffect]
    exact advance base i _ pc

theorem stepMadd {base stop : Address} {s : Machine} {i : Nat} {d a b c : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .dataProc3 .W64 .MADD (g d) (g a) (g b) (g c))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s c + reg s a * reg s b)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op, maddEffect]
    exact advance base i _ pc

theorem stepCond {base stop : Address} {s : Machine} {i j : Nat} {cc : CondCode} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .bCond cc delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (if ConditionHolds cc s.pstate then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc + delta) else s.advancePC) = _
    by_cases branch : ConditionHolds cc s.pstate
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepBranch {base stop : Address} {s : Machine} {i j : Nat} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .b delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base j s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    exact jumpTo base i j s pc delta dest

theorem stepCBZ {base stop : Address} {s : Machine} {i j : Nat}
    {r : BitVec 5} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .cbz .W64 false (g r) delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base (if reg s r = 0 then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (.cbz .W64 false (g r) delta) s =
        (if reg s r = 0 then s.setPC (s.pc + delta) else s.advancePC) := by
      simp [Program.evalInst, execInstWithSvc, State.readReg]
    rw [effect]
    by_cases branch : reg s r = 0
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepMove {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .logicalShift .W64 .ORR (g d) .xzr (g r) .LSL 0)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s r)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (.logicalShift .W64 .ORR (g d) .xzr (g r) .LSL 0) s =
          (s.writeReg64 (g d) (reg s r)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg64, RegFile.read,
        shiftVal, shift64, evalLogical, State.writeReg]
    rw [effect]
    exact advance base i _ pc

theorem stepReturn {base stop : Address} {s : Machine} {i : Nat}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .ret .lr)
    (ready : Ready base stop s) (pc : s.pc = site base i) (link : s.readReg64 .lr = stop) :
    Walk base stop [idle base i] s (s.setPC stop) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    change s.setPC (s.readReg64 .lr) = _
    rw [link]

end Quic.AssignIDs.ARM64
