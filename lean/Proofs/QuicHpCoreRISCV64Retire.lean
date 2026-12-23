import Proofs.QuicHpCoreRISCV64Extra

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

open Crypto.AES128CTR.RISCV64 (validAES)
open Quic.HkdfExtract.RISCV64 (hmac_sub_retires hmac_lui_retires hmac_jal_retires
  hmac_c_sub_retires hmac_c_lui_retires_at_width)

structure Accesses (q : Scope) (s : CPU) (events : List Access) : Prop where
  permitted : events.all (Access.permitted s.mem) = true
  grants : ∀ a ∈ events, GrantAt q a

private theorem scalar_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalar inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalar at decoded
  split at decoded <;> try cases decoded
  · simp [validOperands]
    bv_kernel
  · rename_i branch
    cases branch <;> cases decoded

private theorem scalarOp_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalarOp inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalarOp at decoded
  split at decoded
  · cases decoded
    decide
  · split at decoded <;> exact scalar_addi_valid decoded

theorem hmacOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.HMACSHA256.RISCV64.Op} (P : Platform q) (view : Match q m s)
    (even : s.pc.toNat % 2 = 0) (valid : validHmac op = true)
    (memory : Accesses q s (op.accesses s))
    (projection : hmacInstruction (op.width,ast) = some op) :
    Effect q m op.width ast (op.step s) := by
  generalize width : op.width = bytes at projection ⊢
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases y; cases x; cases d; subst bytes
    exact hmac_sub_retires m s P view _ _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact hmac_lui_retires m s P view _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact hmac_jal_retires m s P view _ _ _ (P.profile m view.live).misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact hmac_c_sub_retires m s P view _ _
  next operands =>
    obtain ⟨imm,d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64),bytes⟩) = some op at projection
    obtain rfl := Option.some.inj projection
    exact hmac_c_lui_retires_at_width m s P view _ imm bytes
  next =>
    cases form : scalarOp ast with
    | none => simp [shaInstruction, form] at projection
    | some o =>
      have same : Crypto.HMACSHA256.RISCV64.Op.scalar ⟨o,bytes⟩ = op := by
        simpa [shaInstruction,form] using projection
      subst op
      have baseValid : validOperands o = true := by
        cases o with
        | addi => exact scalarOp_addi_valid form
        | _ => exact valid
      apply Quic.TlsHash.RISCV64.Native.projected_retires P view even baseValid form
      · exact fun a h => memory.grants a (List.mem_cons_of_mem _ h)
      · exact fun a h => List.all_eq_true.mp memory.permitted a (List.mem_cons_of_mem _ h)

/-- A normalized ADDIW executes at the original width, including when Sail
returns it as a compressed redirection. -/
private theorem addiw_at_width {m : Machine} {s : CPU} (P : Platform q) (view : Match q m s)
    {ast : instruction} {n : Nat} {raw : BitVec 12} {x d : regidx}
    (normal : (match expanded ast with | some (.ExecuteAs i) => i | _ => ast) = .ADDIW (raw,x,d)) :
    Effect q m n ast ((s.advance n).put (index d) (((s.reg (index x)).setWidth 32 + raw.signExtend 32).signExtend 64)) := by
  cases x with | Regidx x =>
    cases d with | Regidx d =>
      split at normal
      next inner expansion =>
        rw [normal] at expansion
        apply Quic.HkdfExtract.RISCV64.retireGpr_expanded_to m s P view n ast (.ADDIW (raw,.Regidx x,.Regidx d)) d _
        · rw [executes_expanded expansion]; rfl
        · exact run_ADDIW _ s (view.regs.next _) d x raw
      next =>
        rw [normal]
        exact Quic.HkdfExtract.RISCV64.retireGpr_to m s P view n _ d _ (run_ADDIW _ s (view.regs.next _) d x raw)

theorem chachaOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.ChaCha20.RISCV64.Op} (P : Platform q) (view : Match q m s)
    (even : s.pc.toNat % 2 = 0) (valid : validChaCha op = true)
    (memory : Accesses q s (op.accesses s)) (p : chachaInstruction (op.width,ast) = some op) :
    Effect q m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold chachaInstruction at p
  simp only at p
  split at p
  next raw x d normal =>
    obtain rfl := Option.some.inj p
    exact addiw_at_width P view normal
  next =>
    cases eq : hmacInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.ChaCha20.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact hmacOperand_retire P view even valid memory eq

theorem polyOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.Poly1305.RISCV64.Op} (P : Platform q) (view : Match q m s)
    (even : s.pc.toNat % 2 = 0) (valid : validPoly op = true)
    (memory : Accesses q s (op.accesses s)) (p : polyInstruction (op.width,ast) = some op) :
    Effect q m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold polyInstruction at p
  split at p
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_mul_retires m s P view false _ _ _
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_mul_retires m s P view true _ _ _
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_sltu_retires m s P view _ _ _
  next =>
    cases eq : chachaInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.Poly1305.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact chachaOperand_retire P view even valid memory eq

theorem aesOperands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (P : Platform q) (view : Match q m s) (even : s.pc.toNat % 2 = 0)
    (valid : validAES op = true) (mem : Accesses q s (op.accesses s))
    (p : aesInstruction (op.width,ast) = some op) : Effect q m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold aesInstruction at p
  simp only at p
  split at p
  next imm b d =>
    obtain rfl := Option.some.inj p
    cases b with | Regidx b =>
      cases d with | Regidx d =>
        subst bytes
        let a := s.reg b + imm.signExtend 64
        have occurs : Access.read a .word ∈ (Crypto.AES128CTR.RISCV64.Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Crypto.AES128CTR.RISCV64.Op.accesses,a]
        have aligned := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem.permitted _ occurs)).1
        exact Quic.HkdfExtract.RISCV64.retireGpr_to m s P view 4 _ d _
          (lwu P (view.next _) b d imm aligned (mem.grants _ occurs))
  next r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_seqz_retires m s P view _ _
  next imm r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_xori_retires m s P view _ _ _
  next imm r =>
    obtain rfl := Option.some.inj p
    cases r; subst bytes
    exact aes_bgez_retires m s P view _ _ _ (P.profile m view.live).misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    cases eq : polyInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.AES128CTR.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact polyOperand_retire P view even valid mem eq

end Quic.HpCore.RISCV64.Linux
