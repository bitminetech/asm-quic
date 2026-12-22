import Proofs.QuicTlsHashRISCV64Memory

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


def GrantAt (q : Scope) : Access → Prop
  | .fetch .. => True
  | .read a w => Span q.read a w.bytes
  | .write a w => Span q.write a w.bytes

def Retired (q : Scope) (m : Machine) (s : CPU) (i : instruction) (op : Instruction) : Prop :=
  ∃ u, (retireScalar op.bytes i).run m = .ok true u ∧ Match q u (op.step s) ∧ Frame q m u

theorem keep (P : Platform q) {u : Machine} (h : Match q m s)
    (sys : IntegerFrame m u) (mem : u.mem = m.mem) (t : CPU)
    (regs : RegistersAgree u t) (same : t.mem = s.mem) :
    Match q u t ∧ Frame q m u := by
  have f : Frame q m u := ⟨sys,fun i _ => by rw [mem]⟩
  refine ⟨⟨regs,?_,f.live P h.live⟩,f⟩
  intro a
  rw [same]
  simpa only [view,mem] using h.mirror a

private theorem finishRegisters {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (P : Platform q) (view : Match q m s) (same : ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem)
    (exec : ∃ out, (retireScalar bytes i).run m = .ok true out ∧
      RegistersAgree out ((⟨op,bytes⟩ : Instruction).step s) ∧ out.mem = m.mem ∧
      IntegerFrame m out) : Retired q m s i ⟨op,bytes⟩ := by
  obtain ⟨out, ran, regs, mem, sys⟩ := exec
  exact ⟨out,ran,keep P view sys mem _ regs same⟩

private theorem registersMemory {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (form : arithmeticInstruction op = some i ∨ controlInstruction op = some i) :
    ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem := by
  cases op
  case store => rcases form with impossible | impossible <;> cases impossible
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

private theorem baseArithmetic {op : Op} (valid : validOperands op = true) : arithmeticImmediate op := by
  cases op <;> simp_all [arithmeticImmediate, validOperands]

private theorem baseControl {s : CPU} {op : Op} (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) : controlImmediate s op := by
  cases op <;> simp_all [controlImmediate, validOperands, evenAddress_add even]

/-- Retire an upstream base instruction at its original instruction length. -/
theorem represented_retires {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (P : Platform q) (view : Match q m s) (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) (form : represents i op)
    (data : ∀ a ∈ op.accesses s, GrantAt q a)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    Retired q m s i ⟨op,bytes⟩ ∧ NoRedirect (setNextPC m (s.advance bytes).pc) i := by
  let n := setNextPC m (s.advance bytes).pc
  have nview := view.next (s.advance bytes).pc
  have board := P.profile m view.live
  have next := P.profile n nview.live
  rcases form with arithmetic | control | memory
  · refine ⟨?_, sha_arithmetic_noRedirect n s nview.regs op i arithmetic (baseArithmetic valid)⟩
    exact finishRegisters P view (registersMemory (.inl arithmetic))
      (retireScalar_sha_arithmetic m s view.regs bytes op i arithmetic (baseArithmetic valid))
  · refine ⟨?_, sha_control_noRedirect n s nview.regs op i _ _ control (baseControl even valid)
      (lookup_setNextPC _ _) next.misa (by decide) (fun _ h => P.noLandingPads _ (nview.live.1.system.trans h))⟩
    exact finishRegisters P view (registersMemory (.inr control))
      (retireScalar_sha_control m s view.regs bytes op i _ control (baseControl even valid)
        board.misa (by decide) (fun _ h => P.noLandingPads _ (view.live.1.system.trans h)))
  · cases op <;> try (change (none : Option instruction) = some i at memory; cases memory)
    case load w d b imm =>
      obtain rfl := Option.some.inj memory
      let a := s.reg b + imm

      have read := permissions (.read a w) (by simp [Op.accesses, a])
      have aligned := beq_iff_eq.mp (Bool.and_eq_true_iff.mp read).1
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have effect := effectLoad P nview b d (imm.setWidth 12) w
      dsimp only at effect
      rw [field] at effect
      let ins : instruction := .LOAD (imm.setWidth 12,.Regidx b,.Regidx d,w == .byte,w.bytes)
      have run : (executeSupported ins).run n = .ok (.Retire_Success ()) (writeGpr n d (w.load s.mem a)) := by
        have go := effect aligned (data (.read a w) (by simp [Op.accesses,a]))
        cases w <;> exact go
      obtain ⟨u,done,regs,mem,sys⟩ := retireGpr m s view.regs bytes ins d (w.load s.mem a) run
      exact ⟨⟨u,done,keep P view sys mem _ regs rfl⟩,noRedirect_of_success run⟩
    case store w r b imm =>
      obtain rfl := Option.some.inj memory
      let a := s.reg b + imm
      have write := permissions (.write a w) (by simp [Op.accesses, a])
      have aligned := beq_iff_eq.mp (Bool.and_eq_true_iff.mp write).1
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have effect := effectStore P nview b r (imm.setWidth 12) w
      dsimp only at effect
      rw [field] at effect
      obtain ⟨u,stored,same,frame,mir⟩ := effect aligned (data (.write a w) (by simp [Op.accesses,a]))
      let ins : instruction := .STORE (imm.setWidth 12,.Regidx r,.Regidx b,w.bytes)
      have run : (executeSupported ins).run n = .ok (.Retire_Success ()) u := by
        cases w <;> exact stored
      let pc := (s.advance bytes).pc
      have target : u.regs.get? .nextPC = some pc := by rw [same]; exact lookup_setNextPC _ _
      have regs := nview.regs.of_regs_eq same
      have f : Frame q m (setPC u pc) := Frame.trans
        (Frame.trans (show Frame q m n from ⟨IntegerFrame.setNextPC m pc,fun _ _ => rfl⟩) frame)
        ⟨IntegerFrame.setPC u pc,fun _ _ => rfl⟩
      have finalRegs := regs.setPC pc
      refine ⟨⟨setPC u pc,run_retireScalar m u s view.regs bytes ins pc run target,
        ⟨⟨finalRegs.pc,finalRegs.gprs⟩,mir,f.live P view.live⟩,f⟩, noRedirect_of_success run⟩

/-- The original Sail AST retires to the symbolic result, including upstream
compressed expansion and the compressed no-operation encoding. -/
theorem projected_retires {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (P : Platform q) (view : Match q m s) (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) (project : scalarOp i = some op)
    (data : ∀ a ∈ op.accesses s, GrantAt q a)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    Retired q m s i ⟨op,bytes⟩ := by
  unfold scalarOp at project
  split at project
  case h_1 raw =>
    obtain rfl := Option.some.inj project
    apply finishRegisters P view rfl
    have eq : ((⟨.addi 0 0 0, bytes⟩ : Instruction).step s) = (s.advance bytes).put 0 0 := by
      simp [Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
    rw [eq]
    exact retireGpr m s view.regs bytes (.C_NOP raw) 0 0 rfl
  case h_2 =>
    split at project
    case h_1 base redirect =>
      obtain ⟨retires, terminal⟩ := represented_retires (bytes := bytes) P view even valid
        (scalar_represents base op project) data permissions
      obtain ⟨out,run,agrees,f⟩ := retires
      refine ⟨out,?_,agrees,f⟩
      have expand : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
          .ok (.ExecuteAs base) (setNextPC m (s.advance bytes).pc) := by
        rw [executes_expanded redirect];rfl
      change (retireScalar bytes i).run m = _
      rw [retireScalar_of_expansion m s view.regs bytes i base expand terminal]
      exact run
    case h_2 =>
      exact (represented_retires P view even valid (scalar_represents _ op project) data permissions).1

end Quic.TlsHash.RISCV64.Native
