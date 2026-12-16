import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntGetRISCV64Scalar
import Proofs.QuicDerIntGetBaseline

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem width8_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data))
    (aligned : address.toNat % 8 = 0) :
    (vmem_read_addr (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 8)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := Quic.RISCV64.WordRAM.read_word_single_page s address aligned
  have align := Quic.RISCV64.WordRAM.read_word_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

/-- Lift an ordinary mapped read through the instruction's register address calculation. -/
theorem registerWidth8Read {mapping : LinuxMapping} {s : RAMMachine}
    {pointer off : Address} (reg : regidx)
    (source : (rX_bits reg).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s (pointer + off) 8 (.Load .Data))
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (pointer + off) 8)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source, unmasked]
  have value := width8_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]


theorem frameByte {s : Guest} {t : RAMMachine} (f : ResidentFrame s.footprint s.machine t)
    (a : Address) (ha : s.footprint (s.physicalAt a).toNat) :
    liveByte s t a = liveByte s s.machine a := by
  unfold liveByte
  rw [f.2 _ ha]

theorem mappedAgreement {mapping other : LinuxMapping} {a : Address}
    (n : Nat) (agree : ∀ i < n, mapping.byteAt (address a i) = other.byteAt (address a i)) :
    mappedBytes mapping a n = mappedBytes other a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa only [mappedBytes, address_zero] using agree 0 (by decide)
    | succ n =>
      have head : mapping.byteAt a = other.byteAt a := by simpa [address_zero] using agree 0 (by omega)
      have tail : mappedBytes mapping (a + 1#64) (n+1) = mappedBytes other (a + 1#64) (n+1) := by
        apply ih
        intro i hi
        rw [show a + 1#64 = address a 1 from rfl, address_add]
        exact agree (1 + i) (by omega)
      simp only [mappedBytes, head, tail]

inductive BoundAt : Nat → Nat → BitVec 12 → BitVec 5 → Register → Prop
  | next : BoundAt 0 2 16 5 .x5
  | magnitude : BoundAt 12 3 24 5 .x5
  | start : BoundAt 24 1 8 14 .x14
  | count : BoundAt 28 0 0 15 .x15

theorem stepBound {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {imm : BitVec 12} {dst : BitVec 5} {reg : Register}
    (site : BoundAt i j imm dst reg) (convert : RegisterType reg = Address)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (ptr : t.regs.get? .x11 = some (key l s).bounds) :
    Executes [readAt l.actualEntry i (address (key l s).bounds (8*j)) 8] t
      (advance t reg (convert.symm ▸ word s (address (key l s).bounds (8*j)))
        (address l.actualEntry (i+4))) := by
  let p := key l s
  let a := address p.bounds (8*j)
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have idx : j < 4 := by cases site <;> decide
  obtain ⟨grant, transform⟩ := h.boundsRead staged f' j idx
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 11)).run staged = .ok p.bounds staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) ptr)] <;> rfl
  have addr : p.bounds + sign_extend (m := 64) imm = a := by cases site <;> rfl
  have alignment := h.geometry.alignment (key l s).bounds (by simp)
  change p.bounds.toNat % 8 = 0 at alignment
  have aligned : a.toNat % 8 = 0 := by
    have geom := h.geometry.boundsValid
    change (region p.bounds 32).Valid at geom
    change (address p.bounds (8*j)).toNat % 8 = 0
    rw [add_toNat p.bounds geom (by omega)]
    omega
  have value := registerWidth8Read (r 11) (off := sign_extend (m := 64) imm) src
    (by rw [addr]; exact transform) m mode hm mp user hmode (by rw [addr]; exact grant)
    (by rwa [addr])
  rw [addr] at value
  have readValue : mappedBytes (view s staged) a 8 = word s a := by
    apply mappedAgreement
    intro k hk
    change liveByte s staged (address a k) = liveByte s s.machine (address a k)
    apply frameByte f'
    have eq : address a k = address p.bounds (8*j+k) := address_add _ _ _
    rw [eq]
    exact h.boundsProtected _ (by omega)
  rw [readValue] at value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 11)).run t = .ok p.bounds t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ ptr] <;> rfl
  have observation : (observed (.LOAD (imm, r 11, r dst, false, 8))).run t =
      .ok (readAt l.actualEntry i a 8) t := by
    simp only [observed, run_bind, readPC, pointer, addr, run_pure]
    rfl
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .LOAD (imm, r 11, r dst, false, 8)) := by cases site <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD imm (r 11) (r dst) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [value]
    have ext : extend_value false (word s a) = word s a := by
      simp [extend_value, sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]
    cases site <;> simp [run_bind, ext, run_pure, wX_bits, wX, r] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

inductive InputAt : Nat → BitVec 12 → BitVec 5 → Register → Prop
  | tag : InputAt 52 0 5 .x5
  | len : InputAt 64 1 16 .x16
  | lead : InputAt 92 0 5 .x5
  | second : InputAt 116 1 5 .x5
  | copy : InputAt 192 0 5 .x5

theorem stepInput {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {imm : BitVec 12} {dst : BitVec 5} {reg : Register}
    (inSpan : j < s.extents.input) (site : InputAt i imm dst reg) (convert : RegisterType reg = Address)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (pointer : Address) (ptr : t.regs.get? .x10 = some pointer)
    (addr : pointer + sign_extend (m := 64) imm = address (key l s).input j) :
    Executes [readAt l.actualEntry i (address (key l s).input j) 1] t
      (advance t reg (convert.symm ▸ ((liveByte s s.machine (address (key l s).input j)).zeroExtend 64))
        (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  obtain ⟨grant, transform⟩ := h.inputRead staged f' j inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok pointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := sign_extend (m := 64) imm) src
    (by rw [addr]; exact transform) m mode hm mp user hmode (by rw [addr]; exact grant)
    (Nat.mod_one _)
  rw [addr] at value
  have rd : (vmem_read (r 10) (sign_extend (m := 64) imm) 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (liveByte s s.machine (address (key l s).input j))) staged := by
    simpa [mappedBytes, view, address_zero, frameByte f' _ (h.inputProtected j inSpan)] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have ptr' : (rX_bits (r 10)).run t = .ok pointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (imm, r 10, r dst, true, 1))).run t =
      .ok (readAt l.actualEntry i (address (key l s).input j) 1) t := by
    simp only [observed, run_bind, readPC, ptr', run_pure, addr]
    rfl
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .LOAD (imm, r 10, r dst, true, 1)) := by cases site <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD imm (r 10) (r dst) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    cases site <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)
private theorem storeByteEffect (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (word base physical : Address)
    (atDst : (rX_bits dst).run s = .ok base s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryByteWrite s (base + sign_extend (m := 64) imm) physical) :
    (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (word.truncate 8)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  have write := registerByteWrite dst (off := sign_extend (m := 64) imm) (physical := physical) atDst
    grant (word.truncate 8)
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

private theorem execute_store64 (s t : RAMMachine) (src : regidx) (data : BitVec 64)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 src (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl


inductive WordStoreAt : Nat → BitVec 5 → Prop
  | success : WordStoreAt 144 14
  | rejection : WordStoreAt 224 0

theorem stepStoreWord {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {src : BitVec 5}
    (site : WordStoreAt i src) (v : Address) (fit : 8 ≤ s.extents.next)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (ptr : t.regs.get? .x12 = some (key l s).next)
    (data : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok v (put t .nextPC next)) :
    Executes [writeAt l.actualEntry i (key l s).next 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry (i+4))) (s.physicalAt (key l s).next) v)
        .PC (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok (key l s).next t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r src, r 12, 8))).run t =
      .ok (writeAt l.actualEntry i (key l s).next 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .STORE (0, r src, r 12, 8)) := by cases site <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  have ram := h.nextWrite staged f' fit
  have aligned := h.geometry.alignment (key l s).next (by simp)
  have tp : (rX_bits (r 12)).run staged = .ok (key l s).next staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x12 _ (inStage t _ _ _ (by decide) ptr)]
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned v
  have access : (vmem_write (r 12) 0 8 v (.Store .Data) false false false).run staged =
      .ok (.Ok true) (patchWord staged (s.physicalAt (key l s).next) v) := by
    change (rX_bits (.Regidx 12#5)).run staged = .ok (key l s).next staged at tp
    simp only [EStateM.run] at tp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, tp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact execute_store64 staged _ (r src) v (data _) access
  · exact read_put _ _ _

inductive ByteStoreAt : Nat → BitVec 5 → Prop
  | zero : ByteStoreAt 176 0
  | copy : ByteStoreAt 196 5

theorem stepStoreByte {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {rs : BitVec 5} (site : ByteStoreAt i rs) (within : j < s.extents.magnitude)
    (frame : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address) (pointer : t.regs.get? .x13 = some (address (key l s).magnitude j))
    (source : ∀ next, (rX_bits (r rs)).run (put t .nextPC next) = .ok value (put t .nextPC next)) :
    Executes [writeAt l.actualEntry i (address (key l s).magnitude j) 1] t
      (put (patchRAM (put t .nextPC (address l.actualEntry (i+4)))
        (s.physicalAt (address (key l s).magnitude j)) (value.truncate 8)) .PC (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  let a := address (key l s).magnitude j
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have ptr : (rX_bits (r 13)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ (inStage t _ _ _ (by decide) pointer)] <;> rfl
  have atPtr : (rX_bits (r 13)).run t = .ok a t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ pointer] <;> rfl
  have grant := h.magnitudeWrite staged f' j within
  have seen : (observed (.STORE (0, r rs, r 13, 1))).run t =
      .ok (writeAt l.actualEntry i a 1) t := by
    have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, atPtr, run_pure]
    simp [readAt, writeAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .STORE (0, r rs, r 13, 1)) := by cases site <;> rfl
  have decoded := (decodedSite h frame member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  have effect := storeByteEffect staged (r rs) (r 13) 0 value a (s.physicalAt a) ptr
    (source (address l.actualEntry (i+4)))
    (show OrdinaryByteWrite staged (a + sign_extend (m := 64) (0#12)) (s.physicalAt a) by
      rw [show sign_extend (m := 64) (0#12) = 0#64 by decide, BitVec.add_zero]; exact grant)
  refine .next pc (stepFinish pc decoded seen ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact effect
  · exact read_put _ _ _

end Quic.DerIntGet.RISCV64
