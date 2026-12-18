import Expected.QuicCertSpkiRISCV64Baseline
import Proofs.QuicCertSpkiRISCV64Decode
import Proofs.RISCV64WordRAM
import Proofs.QuicCertSpkiRISCV64Read

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CertSpki.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem Executes.append {a b s t u} (left : Executes a s t) (right : Executes b t u) :
    Executes (a ++ b) s u := by
  induction left with
  | stop => exact right
  | next pc run _ ih => exact .next pc run (ih right)

theorem Executes.unique {a b s t u target}
    (ha : Executes a s t) (hb : Executes b s u)
    (ta : t.regs.get? .PC = some target) (tb : u.regs.get? .PC = some target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  induction ha generalizing b u with
  | stop s =>
    cases hb with
    | stop => exact ⟨rfl, rfl⟩
    | next pc _ _ => exact False.elim (nb _ (by simp) (Option.some.inj (pc.symm.trans ta)))
  | next pc h rest ih =>
    cases hb with
    | stop => exact False.elim (na _ (by simp) (Option.some.inj (pc.symm.trans tb)))
    | next _ h' rest' =>
      have eq := (EStateM.Result.ok.inj (h.symm.trans h'))
      obtain ⟨eq1, eq2⟩ := eq
      cases Option.some.inj eq1
      cases eq2
      obtain ⟨rfl, rfl⟩ := ih rest' ta tb (fun e he => na e (by simp [he]))
        (fun e he => nb e (by simp [he]))
      exact ⟨rfl, rfl⟩

private theorem overwriteNext (s : RAMMachine) (old a : Address) :
    put (put s .nextPC old) .nextPC a = put s .nextPC a := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]

theorem stepFinish {s t : RAMMachine} {pc next : Address} {width : Nat}
    {ins : instruction} {access : Access} (atPC : s.regs.get? .PC = some pc)
    (decoded : fetchDecode.run s = .ok (some (width, ins)) s)
    (seen : (observed ins).run s = .ok access s)
    (effect : (scalar ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    fetchedStep.run s = .ok (some access) (put t .PC next) := by
  simp only [fetchedStep, run_bind, decoded, seen, retire_decoded scalar width ins pc next atPC effect atNext,
    ↓reduceIte, run_pure]

theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ sites) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have e : offset % 2 = 0 := (fetch_extent offset inside).1
  have k := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) {offset : Nat}
    (inside : offset ∈ sites) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  have grant := h.fetch offset inside
  have transport := fetchGranules_of_frame h.stableRead frame (address l.actualEntry offset)
    (halfword offset) (halfword (offset + 2))
    (Or.inl ⟨rfl, Or.inl ⟨offset, inside, rfl, Or.inr rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inl ⟨offset, inside, rfl, Or.inl rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inr ⟨offset, inside, rfl, rfl⟩⟩)
    ⟨grant.word, grant.low, grant.upper⟩
  exact fetch_decode _ t _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame h.misa)
    (landing_disabled_of_frame frame h.misa h.supervisor h.machineConfig h.mode)
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa)
    ⟨transport.word, transport.low, transport.upper⟩

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s reg value pc) :=
  frame_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ProtectedFrame footprint s (setPCs s pc) :=
  frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_put footprint _ .PC pc (by simp [ScratchRegister]))

private theorem readFromFrame {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) {a w}
    (inside : Scope l s a w (.Load .Data)) (initial : ReadGrant s.mapping s.machine a w) :
    ReadGrant s.mapping t a w :=
  ⟨h.stableRead.transformLoad s.machine t a frame.1 initial.unmasked,
   h.stableRead.transport s.machine t a w _ frame.1 frame.2 inside initial.granted⟩

private theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.translationMode
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    ⟨mode, h.stableRead.userMode s.machine t mode frame.1 atMode⟩⟩
private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
private theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x12 = some address)
    (source : s.regs.get? .x13 = some data) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access



private theorem nextAddress (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem atAdvance (t : RAMMachine) (r : Register) (v : RegisterType r) (a : Address) :
    (advance t r v a).regs.get? .PC = some a := read_put _ _ _

theorem atSetPCs (t : RAMMachine) (a : Address) :
    (setPCs t a).regs.get? .PC = some a := read_put _ _ _

theorem inStage (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (neq : r ≠ Register.nextPC) (read : s.regs.get? r = some v) :
    (put s .nextPC pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ neq).trans read

private theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    (observation : (observed ins).run t = .ok (event l.actualEntry i) t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some (event l.actualEntry i)) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]

inductive AddAt : Nat → Nat → BitVec 12 → BitVec 5 → BitVec 5 → Register → Prop
  | at4 : AddAt 4 4 0 0 13 .x13
  | at8 : AddAt 8 4 89 0 6 .x6
  | at24 : AddAt 24 4 789 6 6 .x6
  | at32 : AddAt 32 4 899 6 6 .x6
  | at40 : AddAt 40 4 307 6 6 .x6
  | at60 : AddAt 60 4 1345 6 6 .x6
  | at68 : AddAt 68 4 1537 6 6 .x6
  | at76 : AddAt 76 4 573 6 6 .x6
  | at92 : AddAt 92 4 775 6 6 .x6
  | at100 : AddAt 100 4 1037 6 6 .x6
  | at108 : AddAt 108 4 3534 6 6 .x6
  | at120 : AddAt 120 4 4 0 6 .x6
  | at128 : AddAt 128 4 1 0 13 .x13
  | at136 : AddAt 136 4 42 0 6 .x6
  | at152 : AddAt 152 4 1323 6 6 .x6
  | at160 : AddAt 160 4 387 6 6 .x6
  | at168 : AddAt 168 4 1328 6 6 .x6
  | at180 : AddAt 180 4 33 0 6 .x6
  | at188 : AddAt 188 4 2 0 13 .x13
  | at196 : AddAt 196 4 0 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i w imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address)
    (rx : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+w))) =
      .ok value (put t .nextPC (address l.actualEntry (i+w)))) :
    Executes [event l.actualEntry i] t
      (advance t reg (convert.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (w, .ITYPE (imm, r src, r dst, .ADDI)) := by cases site <;> rfl
  unfold advance
  refine ordinaryStep h fr member pc enc ?_ ?_ ?_
  · simp only [observed, run_bind, readPC, run_pure]
    rfl
  · rw [nextAddress]
    cases site <;> simp only [scalar, execute_ITYPE, run_bind, run_pure, rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

theorem stepStore {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 192))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x13 = some v) :
    Executes [writeAt l.actualEntry 192 s.output 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 196)) (s.physicalAt s.output) v)
        .PC (address l.actualEntry 196)) := by
  let staged := put t .nextPC (address l.actualEntry 196)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 192) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r 13, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 192 s.output 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 192) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact store64_mapped staged _ _ v (h.stableWrite.transport _ _ _ _ f' h.store)
      h.geometry.outputAligned (inStage t _ _ _ (by decide) ptr)
      (inStage t _ _ _ (by decide) data)
  · exact read_put _ _ _

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (w, .BTYPE (delta, r a, r b, rel)))
    (destination : Address) (taken : Bool)
    (effect : ∀ staged, staged = put t .nextPC (address l.actualEntry (i+w)) →
      (execute_BTYPE delta (r a) (r b) rel).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC destination else staged)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if taken then destination else address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.BTYPE (delta, r a, r b, rel))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have decoded : fetchDecode.run t = .ok (some (w, .BTYPE (delta, r a, r b, rel))) t :=
    (decodedSite h f inside pc).trans (congrArg (fun x => EStateM.Result.ok x t) encoding)
  cases taken
  · apply stepFinish pc decoded seen
    · rw [nextAddress]
      exact effect _ rfl
    · exact read_put _ _ _
  · have atNext := read_put (put t .nextPC (address l.actualEntry (i+w))) .nextPC destination
    have exec := stepFinish pc decoded seen
      (by rw [nextAddress]; exact effect _ rfl) atNext
    simpa only [setPCs, overwriteNext] using exec

private theorem jumpEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, zeroWrite]

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 132)) :
    Executes [event l.actualEntry 132] t (setPCs t (address l.actualEntry 192)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 136)
  let target := address l.actualEntry 192
  have hpc := inStage t (address l.actualEntry 136) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 132 + sign_extend (m := 64) (60#21) = target := by
    change l.actualEntry + 132 + (60 : Address) = l.actualEntry + 192
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 132 + sign_extend (m := 64) (60#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 192 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 132) (address l.actualEntry 136) (60#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f' h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 132) t := run_read _ _ _ pc
  have seen : (observed (.JAL (60, r 0))).run t = .ok (event l.actualEntry 132) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 4) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 200)) :
    Executes [event l.actualEntry 200] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 204)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry 204) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 200) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry 200) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 4) rfl seen
    (after := put staged .nextPC (callReturn l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

private def condition (rel : bop) (src1 src2 : Address) : Bool :=
  match rel with
  | .BEQ => src1 == src2
  | .BNE => src1 != src2
  | .BLT => zopz0zI_s src1 src2
  | .BGE => zopz0zKzJ_s src1 src2
  | .BLTU => zopz0zI_u src1 src2
  | .BGEU => zopz0zKzJ_u src1 src2

private theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (4, .BTYPE (delta, r a, r b, rel)))
    (target : Nat) (targetIn : target ∈ sites)
    (destination : address l.actualEntry i + sign_extend (m := 64) delta = address l.actualEntry target)
    (v w : Address)
    (ra : (rX_bits (r a)).run (put t .nextPC (address l.actualEntry (i+4))) =
        .ok v (put t .nextPC (address l.actualEntry (i+4))))
    (rb : (rX_bits (r b)).run (put t .nextPC (address l.actualEntry (i+4))) =
        .ok w (put t .nextPC (address l.actualEntry (i+4))))
    (taken : Bool)
    (cond : condition rel w v = taken) :
    Executes [event l.actualEntry i] t
      (setPCs t (if taken then address l.actualEntry target else address l.actualEntry (i+4))) := by
  apply branchStep h f inside pc encoding (address l.actualEntry target) taken
  intro staged atStage
  subst staged
  let t' := put t .nextPC (address l.actualEntry (i+4))
  have hpc := inStage t (address l.actualEntry (i+4)) _ _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine t' :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump t' (address l.actualEntry target) (alignedSite h target targetIn) (zca_of_frame f' h.misa)
  change (execute_BTYPE delta (r a) (r b) rel).run t' =
    .ok (.Retire_Success ()) (if taken then put t' .nextPC (address l.actualEntry target) else t')
  have ra' : (rX_bits (r a)).run t' = .ok v t' := ra
  have rb' : (rX_bits (r b)).run t' = .ok w t' := rb
  cases rel <;> simp only [condition] at cond <;>
    simp only [execute_BTYPE, run_bind, ra', rb', run_pure, cond] <;>
    split <;> first
      | simp only [run_bind, run_read t' .PC _ hpc]; rw [destination]; exact permit
      | rfl


private theorem stepValue {l s} (h : Loaded l s) {t : RAMMachine}
    {i width : Nat} {ins : instruction} (reg : Register) (v : RegisterType reg)
    (notNext : reg ≠ .nextPC)
    (frame : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (width, ins))
    (obs : (observed ins).run t = .ok (event l.actualEntry i) t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry (i+width))) =
      .ok (.Retire_Success ()) (put (put t .nextPC (address l.actualEntry (i+width))) reg v)) :
    Executes [event l.actualEntry i] t (advance t reg v (address l.actualEntry (i+width))) := by
  refine .next pc ?_ (.stop _)
  change fetchedStep.run t = .ok (some (event l.actualEntry i))
    (put (put (put t .nextPC (address l.actualEntry (i+width))) reg v) .PC
      (address l.actualEntry (i+width)))
  apply ordinaryStep h frame member pc enc obs
  · rwa [nextAddress]
  · exact (read_put_other _ _ _ _ (Ne.symm notNext)).trans (read_put _ _ _)


theorem branch_12 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 12))
    (left : t.regs.get? .x5 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 12] t
      (setPCs t (if a != b then address l.actualEntry 136 else address l.actualEntry 16)) := by
  let staged := put t .nextPC (address l.actualEntry 16)
  have ra : (rX_bits (r 5)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x5 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 5) (delta := 124) rfl
    136 (by decide) (nextAddress _ 12 124) b a rb ra (a != b) rfl

theorem branch_48 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 48))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 48] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 52)) := by
  let staged := put t .nextPC (address l.actualEntry 52)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 144) rfl
    192 (by decide) (nextAddress _ 48 144) b a rb ra (a != b) rfl

theorem branch_80 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 80))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 80] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 84)) := by
  let staged := put t .nextPC (address l.actualEntry 84)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 112) rfl
    192 (by decide) (nextAddress _ 80 112) b a rb ra (a != b) rfl

theorem branch_112 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 112))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 112] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 116)) := by
  let staged := put t .nextPC (address l.actualEntry 116)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 80) rfl
    192 (by decide) (nextAddress _ 112 80) b a rb ra (a != b) rfl

theorem branch_124 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 124))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 124] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 128)) := by
  let staged := put t .nextPC (address l.actualEntry 128)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 68) rfl
    192 (by decide) (nextAddress _ 124 68) b a rb ra (a != b) rfl

theorem branch_140 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 140))
    (left : t.regs.get? .x5 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 140] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 144)) := by
  let staged := put t .nextPC (address l.actualEntry 144)
  have ra : (rX_bits (r 5)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x5 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 5) (delta := 52) rfl
    192 (by decide) (nextAddress _ 140 52) b a rb ra (a != b) rfl

theorem branch_172 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 172))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 172] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 176)) := by
  let staged := put t .nextPC (address l.actualEntry 176)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 20) rfl
    192 (by decide) (nextAddress _ 172 20) b a rb ra (a != b) rfl

theorem branch_184 {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 184))
    (left : t.regs.get? .x7 = some a) (right : t.regs.get? .x6 = some b) :
    Executes [event l.actualEntry 184] t
      (setPCs t (if a != b then address l.actualEntry 192 else address l.actualEntry 188)) := by
  let staged := put t .nextPC (address l.actualEntry 188)
  have ra : (rX_bits (r 7)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x7 _ (inStage t _ _ _ (by decide) left)]
  have rb : (rX_bits (r 6)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) right)]
  exact stepBranch h fr (by decide) pc (a := 6) (b := 7) (delta := 8) rfl
    192 (by decide) (nextAddress _ 184 8) b a rb ra (a != b) rfl

theorem imm_20 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 20))  :
    Executes [event l.actualEntry 20] t (advance t .x6 0xffffffffe7244000 (address l.actualEntry 24)) := by
  refine stepValue h (i := 20) (width := 4) (ins := (.UTYPE (946756, r 6, .LUI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ (by rfl)
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl

theorem imm_28 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 28)) (src : t.regs.get? .x6 = some 0xffffffffe7244315) :
    Executes [event l.actualEntry 28] t (advance t .x6 0xffffe72443150000 (address l.actualEntry 32)) := by
  let staged := put t .nextPC (address l.actualEntry 32)
  have rs : (rX_bits (r 6)).run staged = .ok 0xffffffffe7244315 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 28) (width := 4) (ins := (.SHIFTIOP (16, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 16 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_36 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 36)) (src : t.regs.get? .x6 = some 0xffffe72443150383) :
    Executes [event l.actualEntry 36] t (advance t .x6 0xfce48862a0706000 (address l.actualEntry 40)) := by
  let staged := put t .nextPC (address l.actualEntry 40)
  have rs : (rX_bits (r 6)).run staged = .ok 0xffffe72443150383 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 36) (width := 4) (ins := (.SHIFTIOP (13, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 13 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_44 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 44)) (src : t.regs.get? .x6 = some 0xfce48862a0706133) :
    Executes [event l.actualEntry 44] t (advance t .x6 0xce48862a07061330 (address l.actualEntry 48)) := by
  let staged := put t .nextPC (address l.actualEntry 48)
  have rs : (rX_bits (r 6)).run staged = .ok 0xfce48862a0706133 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 44) (width := 4) (ins := (.SHIFTIOP (4, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 4 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_56 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 56))  :
    Executes [event l.actualEntry 56] t (advance t .x6 0x910c000 (address l.actualEntry 60)) := by
  refine stepValue h (i := 56) (width := 4) (ins := (.UTYPE (37132, r 6, .LUI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ (by rfl)
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl

theorem imm_64 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 64)) (src : t.regs.get? .x6 = some 0x910c541) :
    Executes [event l.actualEntry 64] t (advance t .x6 0x48862a080000 (address l.actualEntry 68)) := by
  let staged := put t .nextPC (address l.actualEntry 68)
  have rs : (rX_bits (r 6)).run staged = .ok 0x910c541 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 64) (width := 4) (ins := (.SHIFTIOP (19, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 19 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_72 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 72)) (src : t.regs.get? .x6 = some 0x48862a080601) :
    Executes [event l.actualEntry 72] t (advance t .x6 0x48862a0806010000 (address l.actualEntry 76)) := by
  let staged := put t .nextPC (address l.actualEntry 76)
  have rs : (rX_bits (r 6)).run staged = .ok 0x48862a080601 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 72) (width := 4) (ins := (.SHIFTIOP (16, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 16 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_88 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 88))  :
    Executes [event l.actualEntry 88] t (advance t .x6 0x420000 (address l.actualEntry 92)) := by
  refine stepValue h (i := 88) (width := 4) (ins := (.UTYPE (1056, r 6, .LUI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ (by rfl)
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl

theorem imm_96 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 96)) (src : t.regs.get? .x6 = some 0x420307) :
    Executes [event l.actualEntry 96] t (advance t .x6 0x1080c1c0000 (address l.actualEntry 100)) := by
  let staged := put t .nextPC (address l.actualEntry 100)
  have rs : (rX_bits (r 6)).run staged = .ok 0x420307 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 96) (width := 4) (ins := (.SHIFTIOP (18, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 18 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_104 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 104)) (src : t.regs.get? .x6 = some 0x1080c1c040d) :
    Executes [event l.actualEntry 104] t (advance t .x6 0x42030701034000 (address l.actualEntry 108)) := by
  let staged := put t .nextPC (address l.actualEntry 108)
  have rs : (rX_bits (r 6)).run staged = .ok 0x1080c1c040d staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 104) (width := 4) (ins := (.SHIFTIOP (14, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 14 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_148 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 148))  :
    Executes [event l.actualEntry 148] t (advance t .x6 0x3706000 (address l.actualEntry 152)) := by
  refine stepValue h (i := 148) (width := 4) (ins := (.UTYPE (14086, r 6, .LUI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ (by rfl)
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl

theorem imm_156 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 156)) (src : t.regs.get? .x6 = some 0x370652b) :
    Executes [event l.actualEntry 156] t (advance t .x6 0x1b832958000 (address l.actualEntry 160)) := by
  let staged := put t .nextPC (address l.actualEntry 160)
  have rs : (rX_bits (r 6)).run staged = .ok 0x370652b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 156) (width := 4) (ins := (.SHIFTIOP (15, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 15 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem imm_164 {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 164)) (src : t.regs.get? .x6 = some 0x1b832958183) :
    Executes [event l.actualEntry 164] t (advance t .x6 0x370652b03060000 (address l.actualEntry 168)) := by
  let staged := put t .nextPC (address l.actualEntry 168)
  have rs : (rX_bits (r 6)).run staged = .ok 0x1b832958183 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x6 _ (inStage t _ _ _ (by decide) src)]
  refine stepValue h (i := 164) (width := 4) (ins := (.SHIFTIOP (17, r 6, r 6, .SLLI)))
    .x6 _ (by decide) fr (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 17 (r 6) (r 6) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, rs, run_pure]
    rfl

theorem load_0 {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 0))
    (ptr : t.regs.get? .x11 = some s.countPointer) :
    Executes [readAt l.actualEntry 0 s.countPointer 8] t
      (advance t .x5 (mappedBytes s.mapping s.countPointer 8) (address l.actualEntry 4)) := by
  let staged := put t .nextPC (address l.actualEntry 4)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (h.countRead)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 11)).run staged = .ok s.countPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.countPointer + 0#64).toNat % 8 = 0 := by simpa [key] using h.geometry.countAligned
  have value := registerWordRead (r 11) (off := 0) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 0) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 11)).run t = .ok s.countPointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ ptr]
  have observation : (observed (.LOAD (0, r 11, r 5, false, 8))).run t =
      .ok (readAt l.actualEntry 0 s.countPointer 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h frame (offset := 0) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 11) (r 5) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping s.countPointer 8)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [signed_word]
    rfl
  · exact (read_put_other _ .x5 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_16 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 0 + 8 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 16))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 16 (address s.span 0) 8] t
      (advance t .x7 (mappedBytes s.mapping (address s.span 0) 8) (address l.actualEntry 20)) := by
  let staged := put t .nextPC (address l.actualEntry 20)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨0, fit, by decide, rfl⟩⟩) (h.spanRead 0 8 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 0#64).toNat % 8 = 0 := by
    have ha : s.span.toNat % 8 = 0 := h.geometry.spanAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have value := registerWordRead (r 10) (off := 0) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 16) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 7, false, 8))).run t =
      .ok (readAt l.actualEntry 16 (address s.span 0) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h frame (offset := 16) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 7) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 0) 8)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [signed_word]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_52 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 8 + 8 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 52))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 52 (address s.span 8) 8] t
      (advance t .x7 (mappedBytes s.mapping (address s.span 8) 8) (address l.actualEntry 56)) := by
  let staged := put t .nextPC (address l.actualEntry 56)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨8, fit, by decide, rfl⟩⟩) (h.spanRead 8 8 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 8#64).toNat % 8 = 0 := by
    have ha : s.span.toNat % 8 = 0 := h.geometry.spanAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have value := registerWordRead (r 10) (off := 8) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 52) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (8, r 10, r 7, false, 8))).run t =
      .ok (readAt l.actualEntry 52 (address s.span 8) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (8#12) = 8 by decide]
  have decoded := decodedSite h frame (offset := 52) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 8 (r 10) (r 7) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 8 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 8) 8)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [signed_word]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_84 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 16 + 8 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 84))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 84 (address s.span 16) 8] t
      (advance t .x7 (mappedBytes s.mapping (address s.span 16) 8) (address l.actualEntry 88)) := by
  let staged := put t .nextPC (address l.actualEntry 88)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨16, fit, by decide, rfl⟩⟩) (h.spanRead 16 8 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 16#64).toNat % 8 = 0 := by
    have ha : s.span.toNat % 8 = 0 := h.geometry.spanAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have value := registerWordRead (r 10) (off := 16) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 84) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (16, r 10, r 7, false, 8))).run t =
      .ok (readAt l.actualEntry 84 (address s.span 16) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (16#12) = 16 by decide]
  have decoded := decodedSite h frame (offset := 84) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 16 (r 10) (r 7) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 16 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 16) 8)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [signed_word]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_116 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 24 + 1 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 116))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 116 (address s.span 24) 1] t
      (advance t .x7 ((mappedBytes s.mapping (address s.span 24) 1).zeroExtend 64) (address l.actualEntry 120)) := by
  let staged := put t .nextPC (address l.actualEntry 120)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨24, fit, by decide, rfl⟩⟩) (h.spanRead 24 1 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 24#64).toNat % 1 = 0 := by omega
  have value := registerWidth1Read (r 10) (off := 24) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 116) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (24, r 10, r 7, true, 1))).run t =
      .ok (readAt l.actualEntry 116 (address s.span 24) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (24#12) = 24 by decide]
  have decoded := decodedSite h frame (offset := 116) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 24 (r 10) (r 7) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 24 1 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 24) 1)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_144 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 0 + 8 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 144))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 144 (address s.span 0) 8] t
      (advance t .x7 (mappedBytes s.mapping (address s.span 0) 8) (address l.actualEntry 148)) := by
  let staged := put t .nextPC (address l.actualEntry 148)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨0, fit, by decide, rfl⟩⟩) (h.spanRead 0 8 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 0#64).toNat % 8 = 0 := by
    have ha : s.span.toNat % 8 = 0 := h.geometry.spanAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have value := registerWordRead (r 10) (off := 0) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 144) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 7, false, 8))).run t =
      .ok (readAt l.actualEntry 144 (address s.span 0) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h frame (offset := 144) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 7) false 8).run staged = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 0) 8)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [signed_word]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem load_176 {l s} (h : Loaded l s) {t : RAMMachine} (fit : 8 + 2 ≤ s.count)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 176))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 176 (address s.span 8) 2] t
      (advance t .x7 ((mappedBytes s.mapping (address s.span 8) 2).zeroExtend 64) (address l.actualEntry 180)) := by
  let staged := put t .nextPC (address l.actualEntry 180)
  have fr : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h fr (Or.inr ⟨rfl, Or.inr ⟨8, fit, by decide, rfl⟩⟩) (h.spanRead 8 2 fit (by decide))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fr
  have source : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have aligned : (s.span + 8#64).toNat % 2 = 0 := by
    have ha : s.span.toNat % 8 = 0 := h.geometry.spanAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have value := registerWidth2Read (r 10) (off := 8) source
    (by simpa [address] using grant.unmasked) m mode hm mp user hmode
    (by simpa [address] using grant.granted) aligned
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 176) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (8, r 10, r 7, true, 2))).run t =
      .ok (readAt l.actualEntry 176 (address s.span 8) 2) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (8#12) = 8 by decide]
  have decoded := decodedSite h frame (offset := 176) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 8 (r 10) (r 7) true 2).run staged = _
    have width : ((PreSail.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    have memRead : (vmem_read (r 10) 8 2 (.Load .Data) false false false).run staged =
        .ok (.Ok (mappedBytes s.mapping (address s.span 8) 2)) staged := by simpa [address] using value
    simp only [execute_LOAD, run_bind, width]
    erw [memRead]
    rfl
  · exact (read_put_other _ .x7 .nextPC _ (by decide)).trans (read_put _ _ _)

end Quic.CertSpki.RISCV64
