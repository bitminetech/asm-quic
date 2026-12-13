import Proofs.QuicDerSigGetRISCV64Scalar

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero address_add region)
open Quic.DerIntGet.RISCV64 (r reg scalar observed advance stepFinish inStage)

theorem readObserve {m : RAMMachine} {b base : Address} {i width : Nat}
    {imm : BitVec 12} {src dst : regidx} {unsigned : Bool}
    (pc : m.regs.get? .PC = some (address b i))
    (ptr : (rX_bits src).run m = .ok base m) :
    (observed (.LOAD (imm, src, dst, unsigned, width))).run m =
      .ok (readAt b i (base + sign_extend (m := 64) imm) width) m := by
  have archPC : (get_arch_pc ()).run m = .ok (address b i) m := run_read _ _ _ pc
  simp only [observed, run_bind, archPC, ptr, run_pure, Int.toNat_natCast]

theorem writeObserve {m : RAMMachine} {b base : Address} {i width : Nat}
    {imm : BitVec 12} {src dst : regidx}
    (pc : m.regs.get? .PC = some (address b i))
    (ptr : (rX_bits dst).run m = .ok base m) :
    (observed (.STORE (imm, src, dst, width))).run m =
      .ok (writeAt b i (base + sign_extend (m := 64) imm) width) m := by
  have archPC : (get_arch_pc ()).run m = .ok (address b i) m := run_read _ _ _ pc
  simp only [observed, run_bind, archPC, ptr, run_pure, Int.toNat_natCast]

theorem storeWordEffect (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (data base physical : Address)
    (atDst : (rX_bits dst).run s = .ok base s) (atData : (rX_bits src).run s = .ok data s)
    (grant : OrdinaryWordWrite s (base + sign_extend (m := 64) imm) physical)
    (aligned : (base + sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) (patchWord s physical data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  have unm := grant.unmasked
  have writes := virtualWordWrite grant aligned data
  have access : (vmem_write dst (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    simp only [EStateM.run] at atDst unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, atDst, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, access]
  rfl

theorem stepStoreWord {l s t i width imm src dst} (h : Loaded l s)
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (encoding : expandedAt i = some (width, .STORE (imm, r src, r dst, 8)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (base v a : Address) (ea : base + sign_extend (m := 64) imm = a)
    (ptr : (rX_bits (r dst)).run t = .ok base t)
    (ptr' : ∀ next, (rX_bits (r dst)).run (put t .nextPC next) = .ok base (put t .nextPC next))
    (val : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok v (put t .nextPC next))
    (grant : ∀ u, CallFrame s u → OrdinaryWordWrite u a (s.physicalAt a))
    (aligned : a.toNat % 8 = 0)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    let next := address l.actualEntry (i+width)
    Executes [writeAt l.actualEntry i a 8] t
      (put (patchWord (put t .nextPC next) (s.physicalAt a) v) .PC next) := by
  dsimp only
  let next := address l.actualEntry (i+width)
  let staged := put t .nextPC next
  have f' := f.scratch .nextPC next (by simp [ScratchRegister]) x1 x2
  have seen := writeObserve (imm := imm) (src := r src) (width := 8) pc ptr
  rw [ea] at seen
  have effect := storeWordEffect staged (r src) (r dst) imm v base (s.physicalAt a)
    (ptr' _) (val _) (ea.symm ▸ grant _ f') (ea.symm ▸ aligned)
  exact .next pc (ordinaryStep h f site pc encoding seen effect (read_put _ _ _)) (.stop _)

theorem stepLoadWord {l s t i width imm src dst} {q : Register} (h : Loaded l s)
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (encoding : expandedAt i = some (width, .LOAD (imm, r src, r dst, false, 8)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (base a : Address) (ea : base + sign_extend (m := 64) imm = a)
    (ptr : (rX_bits (r src)).run t = .ok base t)
    (ptr' : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok base (put t .nextPC next))
    (dstTy : RegisterType q = Address) (notPC : q ≠ .nextPC)
    (set : ∀ m v, (wX_bits (r dst) v).run m = .ok () (put m q (dstTy.symm ▸ v)))
    (grant : ∀ u, CallFrame s u → OrdinaryRead (view s u) u a 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run u = .ok (.Virtaddr a) u)
    (aligned : a.toNat % 8 = 0)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    Executes [readAt l.actualEntry i a 8] t
      (advance t q (dstTy.symm ▸ mappedBytes (view s t) a 8) (address l.actualEntry (i+width))) := by
  let next := address l.actualEntry (i+width)
  let staged := put t .nextPC next
  have f' := f.scratch .nextPC next (by simp [ScratchRegister]) x1 x2
  obtain ⟨rd, transform⟩ := grant staged f'
  obtain ⟨bits, atBits, mprv⟩ := h.mstatus
  obtain ⟨mode, modeKnown⟩ := h.translationMode staged f'
  have atStatus := trackedReg f' (q := .mstatus) (by simp [ScratchRegister]) (by decide) (by decide) atBits
  have user := trackedReg f' (q := .cur_privilege) (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  have value := registerWordRead (r src) (off := sign_extend (m := 64) imm) (ptr' next)
    (by rwa [ea]) bits mode atStatus mprv user modeKnown (by rwa [ea]) (ea.symm ▸ aligned)
  rw [ea] at value
  have seen := readObserve (imm := imm) (dst := r dst) (unsigned := false) (width := 8) pc ptr
  rw [ea] at seen
  refine .next pc ?_ (.stop _)
  unfold advance
  refine ordinaryStep h f site pc encoding seen ?_
    ((read_put_other _ _ _ _ (Ne.symm notPC)).trans (read_put _ _ _))
  change (execute_LOAD imm (r src) (r dst) false 8).run staged = _
  have okWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
  have mapped : mappedBytes (view s staged) a 8 = mappedBytes (view s t) a 8 := rfl
  simp only [execute_LOAD, run_bind, okWidth]
  erw [value]
  simp only [run_bind, mapped]
  erw [set]
  rw [show extend_value false (mappedBytes (view s t) a 8) = _ from BitVec.signExtend_eq _]
  rfl


inductive InputAt : Nat → BitVec 12 → BitVec 5 → Register → Prop
  | tag : InputAt 64 0 6 .x6
  | len : InputAt 76 1 6 .x6

theorem stepInput {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {imm : BitVec 12} {dst : BitVec 5} {reg : Register}
    (inSpan : j < s.extents.input) (site : InputAt i imm dst reg) (convert : RegisterType reg = Address)
    (f : Active s t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (pointer : Address) (ptr : t.regs.get? .x10 = some pointer)
    (addr : pointer + sign_extend (m := 64) imm = address (key l s).input j) :
    Executes [readAt l.actualEntry i (address (key l s).input j) 1] t
      (advance t reg (convert.symm ▸ ((liveByte s s.machine (address (key l s).input j)).zeroExtend 64))
        (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' := (f.update .nextPC (address l.actualEntry (i+4)) (by simp [ScratchRegister])).frame
  obtain ⟨grant, transform⟩ := h.inputRead staged f' j inSpan
  obtain ⟨m, atStart, mp⟩ := h.mstatus
  obtain ⟨mode, hmode⟩ := h.translationMode staged f'
  have hm := trackedReg f' (q := .mstatus) (by simp [ScratchRegister]) (by decide) (by decide) atStart
  have user := trackedReg f' (q := .cur_privilege) (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  have src : (rX_bits (r 10)).run staged = .ok pointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := sign_extend (m := 64) imm) src
    (by rw [addr]; exact transform) m mode hm mp user hmode (by rw [addr]; exact grant)
    (Nat.mod_one _)
  rw [addr] at value
  have rd : (vmem_read (r 10) (sign_extend (m := 64) imm) 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (liveByte s s.machine (address (key l s).input j))) staged := by
    have same : liveByte s staged (address (key l s).input j) = liveByte s s.machine (address (key l s).input j) :=
      liveOfFrame f'.2 _ (h.inputProtected j inSpan)
    simpa [mappedBytes, view, address_zero, same] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have ptr' : (rX_bits (r 10)).run t = .ok pointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (imm, r 10, r dst, true, 1))).run t =
      .ok (readAt l.actualEntry i (address (key l s).input j) 1) t := by
    simp only [observed, run_bind, readPC, ptr', run_pure, addr]
    rfl
  have member : i ∈ offsetsRISCV64 := by cases site <;> decide
  have enc : expandedAt i = some (4, .LOAD (imm, r 10, r dst, true, 1)) := by cases site <;> rfl
  have decoded := (decodedSite h f.frame member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD imm (r 10) (r dst) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    cases site <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)
end Quic.DerSigGet.RISCV64
