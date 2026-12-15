import Proofs.QuicActionARM64Steps

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false

def ordinary (base : Address) (i : Nat) : InstructionEvent :=
  ⟨site base i, 4, none, none⟩
def readAt (base : Address) (i : Nat) (ptr : Address) : InstructionEvent :=
  ⟨site base i, 4, some (ptr, 8), none⟩
def writeAt (base : Address) (i : Nat) (ptr : Address) : InstructionEvent :=
  ⟨site base i, 4, none, some (ptr, 8)⟩

structure ImageScope (base target : Address) : Prop where
  extent : (Region.mk base imageArm.length).Valid
  separate : ¬ (Region.mk base imageArm.length).Contains target

structure Ready (base : Address) (s : State) : Prop where
  alive : s.status = .Running
  image : HasImage base s.mem

inductive Walk (base target : Address) : List InstructionEvent → State → State → Prop where
  | done (s : State) : Walk base target [] s s
  | next {es : List InstructionEvent} {s t : State} {i : Instr}
      (inside : s.pc ≠ target) (alive : s.status = .Running)
      (loaded : (program base).fetchMem s.mem s.pc = some i)
      (tail : Walk base target es ((program base).evalInst i s) t) :
      Walk base target (observe i s :: es) s t

theorem Walk.append {base target : Address} {xs ys : List InstructionEvent} {s t u : State}
    (start : Walk base target xs s t) (finish : Walk base target ys t u) :
    Walk base target (xs ++ ys) s u := by
  induction start with
  | done => exact finish
  | next inside alive loaded _ ih => exact .next inside alive loaded (ih finish)

theorem Walk.finish {base target : Address} {trace : List InstructionEvent} {s t : State}
    (run : Walk base target trace s t) (pc : t.pc = target) (live : t.status = .Running) :
    Executes base target trace s t := by
  induction run with
  | done => exact .returned pc live
  | next inside alive loaded _ ih => exact .next inside alive loaded (ih pc live)

theorem Executes.unique {base target : Address} {xs ys : List InstructionEvent} {s t u : State}
    (first : Executes base target xs s t) (second : Executes base target ys s u) :
    xs = ys ∧ t = u := by
  induction first generalizing ys u with
  | returned pc alive =>
    cases second with
    | returned => exact ⟨rfl, rfl⟩
    | next inside => exact (inside pc).elim
  | next inside alive fetched _ ih =>
    cases second with
    | returned pc => exact (inside pc).elim
    | next _ _ fetched' steps =>
      cases (Option.some.inj (fetched.symm.trans fetched'))
      obtain ⟨rfl, rfl⟩ := ih steps
      exact ⟨rfl, rfl⟩

theorem site_in {base : Address} (r : (Region.mk base imageArm.length).Valid) (i : Fin armWords.length) :
    (Region.mk base imageArm.length).Contains (site base i.val) := by
  exact addressIn r (by have h : i.val < 25 := i.isLt; change 4 * i.val < 100; omega)

theorem single {base target : Address} {s t : State} {e : InstructionEvent}
    (scope : ImageScope base target) (ready : Ready base s) (i : Fin armWords.length)
    (pc : s.pc = site base i.val)
    (event : observe (instructions[i.val]'(by exact i.isLt)) s = e)
    (result : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t) :
    Walk base target [e] s t := by
  rw [← event, ← result]
  have outside : s.pc ≠ target := fun eq => scope.separate (eq ▸ pc.symm ▸ site_in scope.extent i)
  exact .next outside ready.alive (by rw [pc]; exact fetched ready.image i) (.done _)

def place (base : Address) (i : Nat) (s : State) : State := s.setPC (site base i)

theorem advance {base : Address} {i : Nat} {s : State} (pc : s.pc = site base i) :
    s.advancePC = place base (i + 1) s := by
  simp [place, State.advancePC, State.setPC, site, address, pc, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem readyPlace {base : Address} {i : Nat} {s : State} (ready : Ready base s) :
    Ready base (place base i s) := ⟨ready.alive, ready.image⟩

theorem read_writeOther {s : State} {d q : BitVec 5} {v : Address} (different : q ≠ d) :
    reg (s.writeReg64 (g d) v) q = reg s q := by
  by_cases hd : d = 31#5 <;>
    simp [g, reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different, hd]

theorem read_writeSame {s : State} {d : BitVec 5} {v : Address} (valid : d ≠ 31#5) :
    reg (s.writeReg64 (g d) v) d = v := by
  simp [g, reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, valid]

@[simp] theorem regPlace (s : State) (r : BitVec 5) (base : Address) (i : Nat) :
    reg (place base i s) r = reg s r := rfl

@[simp] theorem memPlace (s : State) (base : Address) (i : Nat) :
    (place base i s).mem = s.mem := rfl

@[simp] theorem pcPlace (s : State) (base : Address) (i : Nat) :
    (place base i s).pc = site base i := rfl

theorem stepStore {base target : Address} {s : State} {i : Fin armWords.length}
    {src : Reg} {dst : BitVec 5} {off : Address}
    (op : instructions[i.val]'(by exact i.isLt) = .str .X64 src (.Offset (g dst) off))
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val)
    (allows : s.mem.canWrite (reg s dst + off) 8 = true) :
    Walk base target [writeAt base i.val (reg s dst + off)] s
      (place base (i.val + 1) (s.setMem (s.mem.write64 (reg s dst + off) (s.readReg64 src)))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, writeAt, evalAddrMode, reg, pc]
  · rw [op, stored _ _ _ _ _ allows]
    exact advance pc

theorem stepBump {base target : Address} {s : State} {i : Fin armWords.length}
    {d a : BitVec 5} {b : BitVec 12}
    (op : instructions[i.val]'(by exact i.isLt) = bump d a b)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val) :
    Walk base target [ordinary base i.val] s
      (place base (i.val + 1) (s.writeReg64 (g d) (reg s a + b.zeroExtend 64))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, bump, ordinary, pc]
  · rw [op, bumped]
    exact advance pc

theorem stepReduce {base target : Address} {s : State} {i : Fin armWords.length}
    {r : BitVec 5} {b : BitVec 12}
    (op : instructions[i.val]'(by exact i.isLt) = reduce r b)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val) :
    Walk base target [ordinary base i.val] s
      (place base (i.val + 1) ((s.writeReg64 (g r) (reg s r - b.zeroExtend 64)).setPState
        (flags (reg s r) (b.zeroExtend 64)))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, reduce, ordinary, pc]
  · rw [op, reduced]
    exact advance pc

theorem stepCond {base target : Address} {s : State} {i : Fin armWords.length}
    {cond : CondCode} {off : Int} (destination : Nat)
    (op : instructions[i.val]'(by exact i.isLt) = .bCond cond off)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val)
    (branch : if ConditionHolds cond s.pstate then
      s.pc + BitVec.ofInt 64 off = site base destination else destination = i.val + 1) :
    Walk base target [ordinary base i.val] s (place base destination s) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, ordinary, pc]
  · rw [op]
    simp only [Program.evalInst, execInstWithSvc]
    split <;> rename_i taken
    · rw [if_pos taken] at branch
      exact congrArg s.setPC branch
    · rw [if_neg taken] at branch
      rw [branch]
      exact advance pc

theorem stepMov {base target : Address} {s : State} {i : Fin armWords.length}
    {r : BitVec 5} {v : BitVec 16}
    (op : instructions[i.val]'(by exact i.isLt) = mov r v)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val) :
    Walk base target [ordinary base i.val] s (place base (i.val + 1) (s.writeReg64 (g r) (v.zeroExtend 64))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, mov, ordinary, pc]
  · rw [op, moved]
    exact advance pc

theorem stepRet {base target : Address} {s : State} {i : Fin armWords.length}
    (op : instructions[i.val]'(by exact i.isLt) = .ret .lr)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val)
    (link : s.readReg64 .lr = target) :
    Walk base target [ordinary base i.val] s (s.setPC target) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, ordinary, pc]
  · rw [op]
    simp [Program.evalInst, execInstWithSvc, link]

theorem stepLoad {base target : Address} {s : State} {i : Fin armWords.length}
    {dst src : BitVec 5} {off : Address}
    (op : instructions[i.val]'(by exact i.isLt) = ld dst src off)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val)
    (allows : s.mem.canRead (reg s src + off) 8 = true) :
    Walk base target [readAt base i.val (reg s src + off)] s
      (place base (i.val + 1) (s.writeReg64 (g dst) (s.mem.read64 (reg s src + off)))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, readAt, ld, evalAddrMode, reg, pc]
  · rw [op, loaded _ _ _ _ _ allows]
    exact advance pc

theorem stepPlus {base target : Address} {s : State} {i : Fin armWords.length}
    {d a b : BitVec 5}
    (op : instructions[i.val]'(by exact i.isLt) = plus d a b)
    (scope : ImageScope base target) (ready : Ready base s) (pc : s.pc = site base i.val) :
    Walk base target [ordinary base i.val] s
      (place base (i.val + 1) (s.writeReg64 (g d) (reg s a + reg s b))) := by
  apply single scope ready i pc
  · rw [op]
    simp [observe, plus, ordinary, pc]
  · rw [op, added]
    exact advance pc

theorem readGprOther {s : State} {d q : BitVec 5} {v : Address} (different : q ≠ d) :
    (s.writeReg64 (g d) v).regs.read q = s.regs.read q := by
  by_cases hd : d = 31#5 <;>
    simp [g, State.writeReg64, RegFile.read, RegFile.write, different, hd]

end Quic.Action.ARM64
