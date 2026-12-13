import Proofs.QuicCrxCompactARM64Count

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive ReturnPath where
  | success
  | shortage
  | malformed

def ReturnPath.status : ReturnPath → Word
  | .success => 0
  | .shortage => 1
  | .malformed => 2

def ReturnPath.index : ReturnPath → Nat
  | .success => 70
  | .shortage => 66
  | .malformed => 68

private theorem firstIndex (path : ReturnPath) : path.index < words.length := by
  cases path <;> decide

private theorem secondIndex (path : ReturnPath) : path.index+1 < words.length := by
  cases path <;> decide

def returnTrace (base : Word) (path : ReturnPath) : List Observation :=
  [plain base path.index, plain base (path.index+1)]

def returned (stop : Word) (path : ReturnPath) (s : State) : State :=
  {s with cpu := (s.cpu.writeReg64 (g 0) path.status).setPC stop}

theorem returnStep {base stop : Word} {s : State} (path : ReturnPath)
    (pc : s.cpu.pc = site base path.index) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (link : reg s.cpu 30 = stop) :
    Chain (step base stop) s (returnTrace base path) (returned stop path s) ∧
    (returned stop path s).cpu.pc = stop ∧
    (returned stop path s).cpu.status = .Running ∧
    reg (returned stop path s).cpu 0 = path.status ∧
    (returned stop path s).cpu.mem = s.cpu.mem ∧ frame s (returned stop path s) := by
  let i : Fin words.length := ⟨path.index, firstIndex path⟩
  let j : Fin words.length := ⟨path.index+1, secondIndex path⟩
  let a := (s.cpu.writeReg64 (g 0) path.status).setPC (site base (path.index+1))
  have setStatus : (program base).evalInst instructions[i.val] s.cpu = a := by
    cases path <;>
      simp [i, instructions, ReturnPath.index, ReturnPath.status, Program.evalInst,
        execInstWithSvc, execMoveWide, a, State.writeReg, State.writeReg64, State.setPC,
        State.advancePC, pc, site, offset, BitVec.add_assoc]
  have returnPC : (program base).evalInst instructions[j.val] a = (returned stop path s).cpu := by
    have ret : instructions[j.val] = .ret (g 30) := by cases path <;> rfl
    rw [ret]
    have linkA : reg a 30 = stop := by
      simpa [a, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write] using link
    change a.setPC (reg a 30) = (returned stop path s).cpu
    rw [linkA]
    rfl
  have h₀ := atStep (s := s) (t := {s with cpu := a}) (i := i)
    img live pc (away _) setStatus rfl (o := plain base path.index) (by cases path <;>
      simp [i, plain, observe, instructions, ReturnPath.index, pc])
  have h₁ := atStep (s := {s with cpu := a}) (t := returned stop path s) (i := j)
    img live rfl (away _) returnPC rfl (o := plain base (path.index+1)) (by cases path <;> rfl)
  refine ⟨chainAppend h₀ h₁, rfl, live, ?_, rfl, ?_⟩
  · simp [returned, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · refine ⟨?_, ?_, rfl, rfl⟩
    · intro r keep
      have ne : r ≠ 0#5 := by rintro rfl; contradiction
      simp [returned, State.writeReg64, State.setPC, RegFile.read, RegFile.write, ne]
    · cases s
      rfl

end Quic.CrxCompact.ARM64
