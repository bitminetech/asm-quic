import Proofs.QuicTlsHashRISCV64Retire
import Models.AsmCrypto.RISCV64SailDecodeHMAC

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {q : Scope} {m : Machine} {s : CPU}

/-- The additional register instructions in the HMAC dependency retire
under the same user-mode RAM interpretation as the SHA instructions. -/
def Effect (q : Scope) (m : Machine) (bytes : Nat) (i : instruction) (t : CPU) : Prop :=
  ∃ u, (retireScalar bytes i).run m = .ok true u ∧ Match q u t ∧ Frame q m u

theorem retireGpr_to (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (bytes : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (run : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    Effect q m bytes i ((s.advance bytes).put dst value) := by
  obtain ⟨after, retired, registers, ram, system⟩ :=
    retireGpr m s view.regs bytes i dst value run
  exact ⟨after, retired, keep P view system ram _ registers rfl⟩

theorem retireGpr_expanded_to (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (value : Addr)
    (redirect : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc))
    (run : (executeSupported expanded).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    Effect q m bytes i ((s.advance bytes).put dst value) := by
  let pc := (s.advance bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst value
  have hmem : (setPC written pc).mem = m.mem := by
    change (writeGpr next dst value).mem = m.mem
    rw [writeGpr_mem]
    rfl
  refine ⟨setPC written pc, ?_, keep P view ?_ hmem _ (((view.regs.next pc).put dst value).setPC pc) rfl⟩
  · exact run_retireScalar_expanded m written s view.regs bytes i expanded pc redirect run
      (by simp [written, next])
  · exact ((IntegerFrame.setNextPC m pc).trans
      (IntegerFrame.writeGpr next dst value)).trans (IntegerFrame.setPC written pc)

theorem hmac_sub_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d x y : Reg) :
    Effect q m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB))
      (Crypto.HMACSHA256.RISCV64.Op.step (.sub d x y) s) :=
  retireGpr_to m s P view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SUB)

theorem hmac_c_sub_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d r : cregidx) :
    let dst := index (creg2reg_idx d)
    let rhs := index (creg2reg_idx r)
    Effect q m 2 (.C_SUB (d, r)) (Crypto.HMACSHA256.RISCV64.Op.step (.sub dst dst rhs true) s) := by
  intro dst rhs
  cases hdest : creg2reg_idx d with
  | Regidx rd =>
    cases hsource : creg2reg_idx r with
    | Regidx rr =>
      have names : dst = rd ∧ rhs = rr := by simp only [dst, rhs, hdest, hsource, index, and_self]
      obtain ⟨hd, hr⟩ := names
      rw [hd, hr]
      apply retireGpr_expanded_to m s P view 2 (.C_SUB (d,r))
        (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB)) rd _
      · rw [executes_expanded (show expanded (.C_SUB (d,r)) = some
          (.ExecuteAs (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB))) by
          simp only [expanded, execute_C_SUB, hdest, hsource])]
        rfl
      · exact run_RTYPE _ s (view.regs.next _) rd rd rr .SUB

theorem hmac_lui_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d : Reg) (imm : BitVec 20) :
    Effect q m 4 (.UTYPE (imm, .Regidx d, .LUI))
      (Crypto.HMACSHA256.RISCV64.Op.step (.lui d ((imm ++ 0#12).signExtend 64)) s) :=
  retireGpr_to m s P view 4 _ d _ (run_UTYPE _ s (view.regs.next _) d imm .LUI)

/-- The linked HMAC decoder treats C.LUI as an addition from x0 of the
already expanded upper immediate. Sail retires it through LUI. -/
theorem hmac_c_lui_retires_at_width (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d : Reg) (imm : BitVec 6) (bytes : Nat) :
    let value := (((imm.signExtend 20) ++ 0#12).signExtend 64)
    Effect q m bytes (.C_LUI (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, bytes⟩) s) := by
  intro value
  have hstep : Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, bytes⟩) s =
      (s.advance bytes).put d value := by
    simp [Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
  rw [hstep]
  exact retireGpr_expanded_to m s P view bytes (.C_LUI (imm, .Regidx d))
    (.UTYPE (imm.signExtend 20, .Regidx d, .LUI)) d value rfl
    (run_UTYPE _ s (view.regs.next _) d (imm.signExtend 20) .LUI)

theorem hmac_c_lui_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d : Reg) (imm : BitVec 6) :
    let value := (((imm.signExtend 20) ++ 0#12).signExtend 64)
    Effect q m 2 (.C_LUI (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, 2⟩) s) :=
  hmac_c_lui_retires_at_width m s P view d imm 2

theorem hmac_jal_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d : Reg) (imm : BitVec 21) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Effect q m 4 (.JAL (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.jal d (imm.signExtend 64)) s) := by
  let link := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m link
  let redirected := setNextPC next target
  let written := writeGpr redirected d link
  have hnext := view.regs.next link
  have hsNext := IntegerFrame.setNextPC m link
  have hmisaNext : next.regs.get? .misa = some misaValue :=
    (hsNext.system .misa (by decide)).trans hmisa
  have effect := run_JAL next s hnext d imm link misaValue
    (lookup_setNextPC m link) aligned hmisaNext hzca
  have hpc : written.regs.get? .nextPC = some target := by
    simp [written, redirected]
  have hmem : (setPC written target).mem = m.mem := by
    change (writeGpr redirected d link).mem = m.mem
    rw [writeGpr_mem]
    rfl
  refine ⟨setPC written target, run_retireScalar m written s view.regs 4 _ _ effect hpc,
    keep P view ?_ hmem _ (((hnext.next target).put d link).setPC target) rfl⟩
  · exact ((hsNext.trans (IntegerFrame.setNextPC next target)).trans
      (IntegerFrame.writeGpr redirected d link)).trans (IntegerFrame.setPC _ _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Transfer the linked HMAC program's extra instructions and pass its shared
SHA instruction subset to the corresponding scalar retirement theorem. -/
theorem hmac_retiresTo_of_projected_width (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (bytes : Nat) (ast : instruction) (op : Hop) (misaValue : Addr)
    (projection : hmacInstruction (bytes, ast) = some op)
    (width : op.width = bytes)
    (misa : m.regs.get? .misa = some misaValue) (zca : _get_Misa_C misaValue = 1#1)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (sha : ∀ reference, shaInstruction (bytes, ast) = some reference →
      Effect q m bytes ast (reference.step s)) :
    Effect q m bytes ast (op.step s) := by
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases y
    cases x
    cases d
    exact hmac_sub_retires m s P view _ _ _
  next imm d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases d
    exact hmac_lui_retires m s P view _ imm
  next imm d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases d
    exact hmac_jal_retires m s P view _ imm misaValue misa zca (jumpAligned _ _ rfl)
  next =>
    injection projection with same
    subst op
    change 2 = bytes at width
    subst bytes
    exact hmac_c_sub_retires m s P view _ _
  next operands =>
    obtain ⟨imm, d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64), bytes⟩) =
      some op at projection
    injection projection with same
    subst op
    exact hmac_c_lui_retires_at_width m s P view _ imm bytes
  next =>
    cases decoded : shaInstruction (bytes, ast) with
    | none => simp [decoded] at projection
    | some reference =>
      rw [decoded] at projection
      change some (.scalar reference) = some op at projection
      injection projection with same
      subst op
      exact sha reference decoded

end Quic.HkdfExtract.RISCV64
