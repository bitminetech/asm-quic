import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntGetRISCV64Access
import Proofs.QuicDerIntGetControl

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

inductive GPR where
  | x2 | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x15 | x16
  deriving DecidableEq

def GPR.register : GPR → Register
  | .x2 => .x2
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x13 => .x13
  | .x14 => .x14
  | .x15 => .x15
  | .x16 => .x16

def GPR.bits : GPR → BitVec 5
  | .x2 => 2
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16

def GPR.type (r : GPR) : RegisterType r.register = Address := by cases r <;> rfl

def GPR.write (m : RAMMachine) (r : GPR) (v : Address) (pc : Address) :=
  advance m r.register (r.type.symm ▸ v) pc

def Assignment := GPR → Address

def Assignment.set (f : Assignment) (r : GPR) (v : Address) : Assignment :=
  fun q => if q = r then v else f q

def Resolved (m : RAMMachine) (f : Assignment) : Prop :=
  ∀ r : GPR, m.regs.get? r.register = some (r.type.symm ▸ f r)

theorem Resolved.at {m f} (h : Resolved m f) (r : GPR) :
    (rX_bits (RISCV64.r r.bits)).run m = .ok (f r) m := by
  have eq := h r
  cases r <;>
    simp only [GPR.bits, GPR.register, GPR.type] at eq ⊢ <;>
    simp [RISCV64.r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m _ _ eq]

theorem Resolved.pc {m f} (h : Resolved m f) (reg : Register) (v : RegisterType reg)
    (neq : ∀ r : GPR, r.register ≠ reg) :
    Resolved (put m reg v) f := by
  intro r
  exact (read_put_other _ _ _ _ (neq r)).trans (h r)

theorem Resolved.stage {m f} (h : Resolved m f) (pc : Address) : Resolved (put m .nextPC pc) f :=
  h.pc _ _ (by intro r; cases r <;> decide)

theorem Resolved.setPCs {m f} (h : Resolved m f) (pc : Address) :
    Resolved (RISCV64.setPCs m pc) f :=
  (h.stage pc).pc _ _ (by intro r; cases r <;> decide)

theorem Resolved.write {m f} (h : Resolved m f) (r : GPR) (v : Address) (pc : Address) :
    Resolved (r.write m v pc) (f.set r v) := by
  intro q
  unfold GPR.write advance
  rw [read_put_other _ _ _ _ (by cases q <;> decide)]
  by_cases eq : q = r
  · subst q
    simpa [Assignment.set] using read_put (put m .nextPC pc) r.register (r.type.symm ▸ v)
  · have neq : q.register ≠ r.register := by cases q <;> cases r <;> first | contradiction | decide
    rw [read_put_other _ _ _ _ neq, h.stage pc q]
    simp [Assignment.set, eq]

theorem GPR.scratch (r : GPR) (notSp : r ≠ .x2) : ScratchRegister r.register := by
  cases r <;> simp [GPR.register, ScratchRegister] at notSp ⊢

def entryRegs (s : Guest) : Assignment := fun r => ((s.machine.regs.get? r.register).map (fun v => r.type ▸ v)).getD 0

theorem entryResolved {l s} (h : Loaded l s) : Resolved s.machine (entryRegs s) := by
  intro r
  have member : r.register ∈ [Register.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16] := by
    cases r <;> decide
  have someReg := h.registers _ member
  unfold entryRegs
  generalize eq : s.machine.regs.get? r.register = val at someReg ⊢
  cases val with
  | none => contradiction
  | some v => cases r <;> rfl

structure Located (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest)
    (m : RAMMachine) (i : Nat) (f : Assignment) : Prop where
  pc : m.regs.get? .PC = some (address l.actualEntry i)
  frame : ResidentFrame s.footprint s.machine m
  regs : Resolved m f

theorem Located.entry {l s} (h : Loaded l s) : Located l s s.machine 0 (entryRegs s) :=
  ⟨by simpa [address_zero] using h.atPC, resident_refl _ _, entryResolved h⟩

theorem Located.advance {l s m i f} (a : Located l s m i f)
    (r : GPR) (scratch : r ≠ .x2) (v : Address) (j : Nat) :
    Located l s (r.write m v (address l.actualEntry j)) j (f.set r v) :=
  ⟨atAdvance _ _ _ _, resident_trans a.frame (frameAdvance _ _ _ _ _ (r.scratch scratch)),
    a.regs.write _ _ _⟩

theorem Located.go {l s m i f} (a : Located l s m i f) (j : Nat) :
    Located l s (setPCs m (address l.actualEntry j)) j f :=
  ⟨atSetPCs _ _, resident_trans a.frame (frameSetPCs _ _ _), a.regs.setPCs _⟩


def rvOperand (f : Assignment) (r : Option GPR) : Address :=
  match r with
  | none => 0
  | some q => f q

def operandIndex (r : Option GPR) : BitVec 5 := (r.map GPR.bits).getD 0

theorem Resolved.operand {m f} (a : Resolved m f) (r : Option GPR) :
    (rX_bits (RISCV64.r (operandIndex r))).run m = .ok (rvOperand f r) m := by
  cases r with
  | none => rfl
  | some q => exact a.at q

structure Block (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (m : RAMMachine)
    (events : List Access) (i : Nat) (f : Assignment) : Prop where
  finished : ∃ t, Executes events m t ∧ Located l s t i f ∧ t.mem = m.mem ∧
    {t with regs := m.regs, mem := m.mem} = m

theorem Block.one {l s m n e i f}
    (run : Executes [e] m n) (atEnd : Located l s n i f)
    (mem : n.mem = m.mem) (ctrl : {n with regs := m.regs, mem := m.mem} = m) :
    Block l s m [e] i f :=
  ⟨n, run, atEnd, mem, ctrl⟩

theorem Block.append {l s m events i f extra j out}
    (a : Block l s m events i f)
    (b : ∀ {n}, Located l s n i f → Block l s n extra j out) :
    Block l s m (events ++ extra) j out := by
  obtain ⟨n, hn, an, mn, cn⟩ := a.finished
  obtain ⟨t, ht, atEnd, mt, ct⟩ := (b an).finished
  refine ⟨t, hn.append ht, atEnd, mt.trans mn, ?_⟩
  have eq := congrArg (fun u : RAMMachine => {u with regs := m.regs, mem := m.mem}) ct
  exact eq.trans cn

theorem Located.add {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (dest : GPR) (src : Option GPR) (imm : BitVec 12)
    (site : AddAt i 4 imm (operandIndex src) dest.bits dest.register)
    (scratch : dest ≠ .x2) :
    Block l s m [event l.actualEntry i] (i+4)
      (f.set dest (rvOperand f src + sign_extend (m := 64) imm)) :=
  Block.one
    (stepAdd h site dest.type a.frame a.pc _ ((a.regs.stage _).operand src))
    (a.advance dest scratch _ _) rfl (by cases m <;> rfl)

theorem Located.math {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (dest lhs rhs : GPR) (op : rop)
    (site : RegisterOp i rhs.bits lhs.bits dest.bits op dest.register)
    (scratch : dest ≠ .x2) :
    Block l s m [event l.actualEntry i] (i+4)
      (f.set dest (mathResult op (f lhs) (f rhs))) :=
  Block.one
    (stepMath h site dest.type a.frame a.pc _ _ ((a.regs.stage _).at lhs) ((a.regs.stage _).at rhs))
    (a.advance dest scratch _ _) rfl (by cases m <;> rfl)

theorem Located.bound {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (dest : GPR) (j : Nat) {imm : BitVec 12}
    (site : BoundAt i j imm dest.bits dest.register) (scratch : dest ≠ .x2)
    (ptr : f .x11 = (key l s).bounds) :
    Block l s m [readAt l.actualEntry i (address (key l s).bounds (8*j)) 8] (i+4)
      (f.set dest (word s (address (key l s).bounds (8*j)))) :=
  Block.one
    (stepBound h site dest.type a.frame a.pc (by simpa [GPR.register, GPR.type, ptr] using a.regs .x11))
    (a.advance dest scratch _ _) rfl (by cases m <;> rfl)

theorem Located.input {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (dest : GPR) (j : Nat) {imm : BitVec 12}
    (site : InputAt i imm dest.bits dest.register) (scratch : dest ≠ .x2)
    (span : j < s.extents.input) (ptr : f .x10 + sign_extend (m := 64) imm = address (key l s).input j) :
    Block l s m [readAt l.actualEntry i (address (key l s).input j) 1] (i+4)
      (f.set dest ((liveByte s s.machine (address (key l s).input j)).zeroExtend 64)) :=
  Block.one
    (stepInput h span site dest.type a.frame a.pc _ (by simpa [GPR.register, GPR.type] using a.regs .x10) ptr)
    (a.advance dest scratch _ _) rfl (by cases m <;> rfl)

theorem Located.branch {l s m i f} (a : Located l s m i f)
    (h : Loaded l s) (lhs rhs : Option GPR) (op : bop) {imm : BitVec 13} {dest j : Nat}
    (site : BranchAt i 4 dest imm (operandIndex rhs) (operandIndex lhs) op)
    (test : (if branchTest op (rvOperand f lhs) (rvOperand f rhs) then dest else i+4) = j) :
    Block l s m [event l.actualEntry i] j f := by
  have run := stepBranch h site a.frame a.pc _ _
    (fun next => (a.regs.stage next).operand lhs) (fun next => (a.regs.stage next).operand rhs)
  have eq : (if branchTest op (rvOperand f lhs) (rvOperand f rhs)
      then address l.actualEntry dest else address l.actualEntry (i+4)) = address l.actualEntry j := by
    rw [← test]
    split <;> rfl
  rw [eq] at run
  exact Block.one run (a.go j) rfl (by cases m <;> rfl)

theorem Located.jump {l s m f} (a : Located l s m 124 f) (h : Loaded l s) :
    Block l s m [event l.actualEntry 124] 136 f :=
  Block.one (stepJump h a.frame a.pc) (a.go 136) rfl (by cases m <;> rfl)

theorem Block.normalize {l s m events i} {f : Assignment} {r old new}
    (b : Block l s m events i (f.set r old)) (eq : old = new) :
    Block l s m events i (f.set r new) := eq ▸ b

end Quic.DerIntGet.RISCV64
