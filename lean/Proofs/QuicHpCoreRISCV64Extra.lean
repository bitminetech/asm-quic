import Proofs.QuicHkdfExtractRISCV64Retire
import Proofs.AsmCrypto.AES128CTR.RISCV64SailLinked

noncomputable section
namespace Quic.HpCore.RISCV64.Linux
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Quic.HkdfExtract.RISCV64 (Effect)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {q : Scope} {m : Machine} {s : CPU}

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, Functions.not])


theorem lwu (P : Platform q) (v : Match q m s) (base dst : Crypto.RISCV64.Reg)
    (imm : BitVec 12) :
    let a := s.reg base + imm.signExtend 64
    a.toNat % 4 = 0 → Span q.read a 4 →
    (Quic.RVPlatform.execute_LOAD imm (.Regidx base) (.Regidx dst) true 4).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((s.mem.read32 a).zeroExtend 64)) := by
  let w : Width := .word
  intro a aligned allowed
  obtain ⟨ram,unmasked⟩ := P.load _ v.live _ w aligned allowed
  have pr := P.profile m v.live
  have adr := transform m s base (imm.signExtend 64) w.bytes (.Load .Data) v.regs unmasked
  have val := virtualRead pr v.mirror a w.bytes (by decide)
    (scalarDataRAM_of_aligned m a w pr.mask aligned) ram
  let unsigned := true
  have read :
      (Quic.RVPlatform.vmem_read (.Regidx base) (imm.signExtend 64) w.bytes (.Load .Data) false false false).run m =
        .ok (.Ok (readValue s.mem a w.bytes)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [Quic.RVPlatform.vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value unsigned (readValue s.mem a w.bytes))
  simp only [EStateM.run] at read wr
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by decide
  have value : extend_value unsigned (readValue s.mem a w.bytes) = (s.mem.read32 a).zeroExtend 64 := by
    simp [unsigned,w,Width.bytes,extend_value,readValue_four,zero_extend,Sail.BitVec.zeroExtend]
  rw [← value]
  change (Quic.RVPlatform.execute_LOAD imm (.Regidx base) (.Regidx dst) unsigned w.bytes).run m = _
  simp [Quic.RVPlatform.execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, wr,
    RETIRE_SUCCESS]


theorem poly_mul_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (high : Bool) (d x y : Reg) :
    Effect q m 4 (mulInstruction high d x y)
      (Crypto.Poly1305.RISCV64.Op.step (.mul high d x y) s) := by
  obtain ⟨after, retired, registers, ram, system⟩ :=
    retireScalar_mul m s view.regs high d x y
  exact ⟨after, retired, keep P view system ram _ registers rfl⟩

theorem poly_sltu_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d x y : Reg) :
    Effect q m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SLTU))
      (Crypto.Poly1305.RISCV64.Op.step (.sltu d x y) s) :=
  Quic.HkdfExtract.RISCV64.retireGpr_to m s P view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SLTU)

theorem aes_seqz_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d x : Reg) :
    Effect q m 4 (.ITYPE (1#12, .Regidx x, .Regidx d, .SLTIU))
      (Crypto.AES128CTR.RISCV64.Op.step (.setIfZero d x) s) := by
  have hZero : (s.reg x).toNat < (BitVec.signExtend 64 (1#12)).toNat ↔ s.reg x = 0 := by
    change (s.reg x).toNat < 1 ↔ s.reg x = 0
    rw [← BitVec.toNat_inj]
    change (s.reg x).toNat < 1 ↔ (s.reg x).toNat = 0
    omega
  let next := setNextPC m (s.advance 4).pc
  have effect := run_ITYPE next s (view.regs.next _) d x 1#12 .SLTIU
  simp only [hZero] at effect
  exact Quic.HkdfExtract.RISCV64.retireGpr_to m s P view 4 _ d _ effect

theorem aes_xori_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (d x : Reg) (imm : BitVec 12) :
    Effect q m 4 (.ITYPE (imm, .Regidx x, .Regidx d, .XORI))
      (Crypto.AES128CTR.RISCV64.Op.step (.xorImmediate d x (imm.signExtend 64)) s) :=
  Quic.HkdfExtract.RISCV64.retireGpr_to m s P view 4 _ d _ (run_ITYPE _ s (view.regs.next _) d x imm .XORI)

theorem aes_bgez_retires (m : Machine) (s : CPU) (P : Platform q) (view : Match q m s)
    (x : Reg) (imm : BitVec 13) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Effect q m 4 (.BTYPE (imm, .Regidx 0, .Regidx x, .BGE))
      (Crypto.AES128CTR.RISCV64.Op.step (.branchNonnegative x (imm.signExtend 64)) s) := by
  let pc := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m pc
  let ast : instruction := .BTYPE (imm, .Regidx 0, .Regidx x, .BGE)
  have hnext := view.regs.next pc
  have hsNext := IntegerFrame.setNextPC m pc
  have hmisaNext : next.regs.get? .misa = some misaValue :=
    (hsNext.system .misa (by decide)).trans hmisa
  have effect := run_BTYPE next s hnext x 0 imm .BGE misaValue aligned hmisaNext hzca
  have htest : branchTaken .BGE (s.reg x) (s.reg 0) = decide (0 ≤ (s.reg x).toInt) := by
    simp only [branchTaken, reg_zero]
    rfl
  by_cases taken : 0 ≤ (s.reg x).toInt
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) (setNextPC next target) := by
      simpa only [htest, decide_eq_true taken, if_true] using effect
    have retired := run_retireScalar m (setNextPC next target) s view.regs 4 ast target
      run (lookup_setNextPC next target)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_pos taken]
    refine ⟨_, retired, keep (u := setPC (setNextPC next target) target) P view ?_ rfl _ ((hnext.next target).setPC target) rfl⟩
    exact (hsNext.trans (IntegerFrame.setNextPC next target)).trans
      (IntegerFrame.setPC _ _)
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) next := by
      simpa only [htest, decide_eq_false taken, Bool.false_eq_true, if_false] using effect
    have retired := run_retireScalar m next s view.regs 4 ast pc run (lookup_setNextPC m pc)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_neg taken]
    exact ⟨_, retired, keep P view (hsNext.trans (IntegerFrame.setPC next pc)) rfl _ (hnext.setPC pc) rfl⟩

end Quic.HpCore.RISCV64.Linux
