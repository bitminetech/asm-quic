import Expected.QuicSigalgsOkRISCV64Baseline
import Proofs.QuicSigalgsOkRISCV64Decode
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.SigalgsOk.RISCV64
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
    (seen : (observed width ins).run s = .ok access s)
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
  exact fetch_decode _ t _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame h.misa)
    (landing_disabled_of_frame frame h.misa h.supervisor h.machineConfig h.mode)
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa)
    (h.fetch t frame offset inside)

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s reg value pc) :=
  frame_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ProtectedFrame footprint s (setPCs s pc) :=
  frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_put footprint _ .PC pc (by simp [ScratchRegister]))

private theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    h.translationMode t frame.1⟩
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

private theorem widthRVC (i : Nat) (hi : i ∈ sites) :
    ((expandedAt i).get!).1 = 4 ↔ isRVC (halfword i) = false := by
  rcases allSites hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem width_nat {l s} (h : Loaded l s) (i : Nat) :
    (address l.actualEntry i).toNat % 4 = i % 4 := by
  have hh := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

private theorem width_at {l s} (h : Loaded l s) {i w : Nat} (hi : i ∈ sites)
    (hw : ((expandedAt i).get!).1 = w) :
    (⟨address l.actualEntry i,
      if (address l.actualEntry i).toNat % 4 = 0 ∨ w = 4 then 4 else 2, rd, wr⟩ : Access) =
    event (key l s) i rd wr := by
  rw [width_nat h i, ← hw]
  simp only [event, key, fetchWidth, widthRVC i hi]

private theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    (observation : (observed width ins).run t = .ok (event (key l s) i) t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some (event (key l s) i)) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]

inductive AddAt : Nat → Nat → BitVec 12 → BitVec 5 → BitVec 5 → Register → Prop
  | clearFound : AddAt 2 2 0 0 17 .x17
  | minimum : AddAt 4 2 4 0 14 .x14
  | ceiling : AddAt 12 2 (-1) 14 14 .x14
  | payload : AddAt 36 2 (-2) 13 13 .x13
  | advance : AddAt 42 2 2 10 10 .x10
  | high : AddAt 52 2 4 0 16 .x16
  | low : AddAt 58 2 3 0 16 .x16
  | loop : AddAt 64 2 (-2) 13 13 .x13
  | found : AddAt 70 2 1 0 17 .x17
  | success : AddAt 76 2 0 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i w imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address)
    (rx : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+w))) =
      .ok value (put t .nextPC (address l.actualEntry (i+w)))) :
    Executes [event (key l s) i] t
      (advance t reg (convert.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (w, .ITYPE (imm, r src, r dst, .ADDI)) := by cases site <;> rfl
  unfold advance
  refine ordinaryStep h fr member pc enc ?_ ?_ ?_
  · simp only [observed, run_bind, readPC, run_pure]
    apply congrArg (fun a => EStateM.Result.ok a t)
    exact width_at h member (by cases site <;> rfl)
  · rw [nextAddress]
    cases site <;> simp only [scalar, execute_ITYPE, run_bind, run_pure, rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (w, .BTYPE (delta, r a, r b, rel)))
    (destination : Address) (taken : Bool)
    (effect : ∀ staged, staged = put t .nextPC (address l.actualEntry (i+w)) →
      (execute_BTYPE delta (r a) (r b) rel).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC destination else staged)) :
    Executes [event (key l s) i] t
      (setPCs t (if taken then destination else address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed w (.BTYPE (delta, r a, r b, rel))).run t = .ok (event (key l s) i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    apply congrArg (fun a => EStateM.Result.ok a t)
    exact width_at h inside (by rw [encoding]; rfl)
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

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : i = 78)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event (key l s) i] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i + 2))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry (i + 2)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed 2 (.JALR (0, r 1, r 0))).run t = .ok (event (key l s) i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    apply congrArg (fun a => EStateM.Result.ok a t)
    exact width_at h (by subst i; decide) (by subst i; rfl)
  have member : i ∈ sites := by subst i; decide
  have encoding : expandedAt i = some (2, .JALR (0, r 1, r 0)) := by subst i; rfl
  have exec := ordinaryStep h f member pc encoding seen
    (after := put staged .nextPC (callReturn l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

def condition (rel : bop) (src1 src2 : Address) : Bool :=
  match rel with
  | .BEQ => src1 == src2
  | .BNE => src1 != src2
  | .BLT => zopz0zI_s src1 src2
  | .BGE => zopz0zKzJ_s src1 src2
  | .BLTU => zopz0zI_u src1 src2
  | .BGEU => zopz0zKzJ_u src1 src2

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i wlen target : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (wlen, .BTYPE (delta, r a, r b, rel)))
    (targetSite : target ∈ sites)
    (destination : address l.actualEntry i + sign_extend (m := 64) delta = address l.actualEntry target)
    (v w : Address)
    (ra : (rX_bits (r a)).run (put t .nextPC (address l.actualEntry (i+wlen))) =
        .ok v (put t .nextPC (address l.actualEntry (i+wlen))))
    (rb : (rX_bits (r b)).run (put t .nextPC (address l.actualEntry (i+wlen))) =
        .ok w (put t .nextPC (address l.actualEntry (i+wlen))))
    (taken : Bool)
    (cond : condition rel w v = taken) :
    Executes [event (key l s) i] t
      (setPCs t (if taken then address l.actualEntry target else address l.actualEntry (i+wlen))) := by
  apply branchStep h f inside pc encoding (address l.actualEntry target) taken
  intro staged atStage
  subst staged
  let t' := put t .nextPC (address l.actualEntry (i+wlen))
  have hpc := inStage t (address l.actualEntry (i+wlen)) _ _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine t' :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump t' (address l.actualEntry target) (alignedSite h target targetSite) (zca_of_frame f' h.misa)
  change (execute_BTYPE delta (r a) (r b) rel).run t' =
    .ok (.Retire_Success ()) (if taken then put t' .nextPC (address l.actualEntry target) else t')
  have ra' : (rX_bits (r a)).run t' = .ok v t' := ra
  have rb' : (rX_bits (r b)).run t' = .ok w t' := rb
  cases rel <;> simp only [condition] at cond <;>
    simp only [execute_BTYPE, run_bind, ra', rb', run_pure, cond] <;>
    split <;> first
      | simp only [run_bind, run_read t' .PC _ hpc]; rw [destination]; exact permit
      | rfl


private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem executeWord (s : RAMMachine) (data : BitVec 64)
    (src dst : BitVec 5) (reg : Register) (convert : RegisterType reg = Address)
    (read : (vmem_read (r src) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s)
    (result : (wX_bits (r dst) data).run s = .ok () (put s reg (convert.symm ▸ data))) :
    (execute_LOAD 0 (r src) (r dst) false 8).run s =
      .ok (.Retire_Success ()) (put s reg (convert.symm ▸ data)) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word, run_bind, result]
  rfl

private theorem signZero : sign_extend (m := 64) (0#12) = 0#64 := by decide
private theorem signOne : sign_extend (m := 64) (1#12) = 1#64 := by decide

theorem stepLengthLoad {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 0))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x11 = some s.countPointer) :
    Executes [event (key l s) 0 (some (s.countPointer, 8))] t
      (advance t .x13 (word s s.countPointer) (address l.actualEntry 2)) := by
  let staged := put t .nextPC (address l.actualEntry 2)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.countRead staged f'
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 11)).run staged = .ok s.countPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWordRead (r 11) (off := 0) src
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (by simpa [key] using h.geometry.countAligned)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 0) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 11)).run t = .ok s.countPointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ ptr]
  have observation : (observed 2 (.LOAD (0, r 11, r 13, false, 8))).run t =
      .ok (event (key l s) 0 (some (s.countPointer, 8))) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    change _ = _
    simp only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from signZero, BitVec.add_zero]
    apply congrArg (fun a => EStateM.Result.ok a t)
    exact width_at h (i := 0) (by decide) rfl
  have decoded := decodedSite h f (offset := 0) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have mapped : mappedBytes (liveMapping s staged) s.countPointer 8 = word s s.countPointer := by
      have eq : (liveMapping s staged).byteAt = (liveMapping s s.machine).byteAt := by
        funext a
        simp [liveMapping, liveByte, staged, put, mem]
      unfold word
      simp only [mappedBytes, eq]
    exact executeWord staged _ 11 13 .x13 rfl (by simpa [mapped] using value) rfl
  · exact (read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _)


private theorem execute_store64 (s t : RAMMachine) (source : regidx) (off : BitVec 12) (data : BitVec 64)
    (read : (rX_bits source).run s = .ok data s)
    (write : (vmem_write (r 12) (sign_extend (m := 64) off) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE off source (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
private theorem store64_mapped (s : RAMMachine) (pointer physical data : BitVec 64)
    (source : regidx) (off : BitVec 12)
    (ram : OrdinaryWordWrite s (pointer + sign_extend (m := 64) off) physical)
    (aligned : (pointer + sign_extend (m := 64) off).toNat % 8 = 0)
    (ptr : s.regs.get? .x12 = some pointer)
    (rd : (rX_bits source).run s = .ok data s) :
    (execute_STORE off source (r 12) 8).run s =
      .ok (.Retire_Success ()) (patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok pointer s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 pointer ptr]
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) (sign_extend (m := 64) off) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok pointer s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ source off data rd access

theorem stepStore {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 72))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x17 = some v) :
    Executes [event (key l s) 72 none (some (s.output, 8))] t
      (put (patchWord (put t .nextPC (address l.actualEntry 76)) (s.physicalAt s.output) v)
        .PC (address l.actualEntry 76)) := by
  let staged := put t .nextPC (address l.actualEntry 76)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 72) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed 4 (.STORE (0, r 17, r 12, 8))).run t =
      .ok (event (key l s) 72 none (some (s.output, 8))) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    change _ = _
    simp only [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from signZero, BitVec.add_zero]
    simp [event, key, fetchWidth]
  have decoded := decodedSite h f (offset := 72) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 17)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x17 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.store staged f'
    have alignment : (s.output + sign_extend (m := 64) (0#12)).toNat % 8 = 0 := by
      have h0 : s.output.toNat % 8 = 0 := h.geometry.outputAligned
      rw [show sign_extend (m := 64) (0#12) = 0 by decide]
      change ((s.output.toNat + 0) % 18446744073709551616) % 8 = 0
      omega
    exact store64_mapped staged s.output _ v (r 17) 0 (by rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from signZero, BitVec.add_zero]; exact wr) alignment
      (inStage t _ _ _ (by decide) ptr) reg
  · exact read_put _ _ _


theorem stepByte0 {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat} (site : i = 24 ∨ i = 44) (inSpan : j + 0 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some (address s.span j)) :
    Executes [readAt (key l s) i (j+0)] t
      (advance t .x14 ((before s (address s.span (j+0))).zeroExtend 64) (address l.actualEntry (i+4))) := by
  have offset : address s.span j + 0#64 =
      address s.span (j+0) := by
    exact nextAddress _ _ 0
  have member : i ∈ sites := by rcases site with rfl | rfl <;> decide
  have wid : ((expandedAt i).get!).1 = 4 := by rcases site with rfl | rfl <;> rfl
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' (j+0) inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok (address s.span j) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 0) src
    (by rw [show address s.span j + (0 : Address) = address s.span (j+0) from offset]
        exact grant.unmasked) m mode hm mp user hmode
    (by rw [show address s.span j + (0 : Address) = address s.span (j+0) from offset]
        exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span (j+0)))) staged := by
    have haddr : address s.span j + (0 : Address) = address s.span (j+0) := offset
    simpa [mappedBytes, haddr, offset, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok (address s.span j) t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed 4 (.LOAD (0, r 10, r 14, true, 1))).run t =
      .ok (readAt (key l s) i (j+0)) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from signZero, offset]
    have ht := width_at h member wid (rd := some (address s.span (j+0), 1)) (wr := none)
    simpa only [readAt, key, or_true, if_true] using congrArg (fun a => EStateM.Result.ok a t) ht
  have enc : expandedAt i = some (4, .LOAD (0, r 10, r 14, true, 1)) := by
    rcases site with rfl | rfl <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 14) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x14 .nextPC _ (by decide)).trans (read_put _ _ _)


theorem stepByte1 {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat} (site : i = 28 ∨ i = 48) (inSpan : j + 1 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some (address s.span j)) :
    Executes [readAt (key l s) i (j+1)] t
      (advance t .x15 ((before s (address s.span (j+1))).zeroExtend 64) (address l.actualEntry (i+4))) := by
  have offset : address s.span j + 1#64 =
      address s.span (j+1) := by
    exact nextAddress _ _ 1
  have member : i ∈ sites := by rcases site with rfl | rfl <;> decide
  have wid : ((expandedAt i).get!).1 = 4 := by rcases site with rfl | rfl <;> rfl
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' (j+1) inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok (address s.span j) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 1) src
    (by rw [show address s.span j + (1 : Address) = address s.span (j+1) from offset]
        exact grant.unmasked) m mode hm mp user hmode
    (by rw [show address s.span j + (1 : Address) = address s.span (j+1) from offset]
        exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 1 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span (j+1)))) staged := by
    have haddr : address s.span j + (1 : Address) = address s.span (j+1) := offset
    simpa [mappedBytes, haddr, offset, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok (address s.span j) t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed 4 (.LOAD (1, r 10, r 15, true, 1))).run t =
      .ok (readAt (key l s) i (j+1)) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    rw [show sign_extend (m := 64) (1 : BitVec 12) = 1#64 from signOne, offset]
    have ht := width_at h member wid (rd := some (address s.span (j+1), 1)) (wr := none)
    simpa only [readAt, key, or_true, if_true] using congrArg (fun a => EStateM.Result.ok a t) ht
  have enc : expandedAt i = some (4, .LOAD (1, r 10, r 15, true, 1)) := by
    rcases site with rfl | rfl <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 1 (r 10) (r 15) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x15 .nextPC _ (by decide)).trans (read_put _ _ _)


theorem stepAlu {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {ins : instruction} {dst : Register} {val : RegisterType dst}
    (f : ProtectedFrame s.footprint s.machine t)
    (member : i ∈ sites) (encoding : expandedAt i = some (w, ins))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (scratch : .nextPC ≠ dst)
    (obs : ∀ q, (get_arch_pc ()).run q = .ok (address l.actualEntry i) q →
      (observed w ins).run q = .ok (event (key l s) i) q)
    (eff : ∀ q, q = put t .nextPC (address l.actualEntry (i+w)) →
      (scalar ins).run q = .ok (.Retire_Success ()) (put q dst val)) :
    Executes [event (key l s) i] t (advance t dst val (address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  unfold advance
  refine ordinaryStep h f member pc encoding (obs t readPC) ?_ ?_
  · rw [nextAddress]
    exact eff _ rfl
  · exact (read_put_other _ _ _ _ scratch).trans (read_put _ _ _)

theorem stepUpper {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 10)) :
    Executes [event (key l s) 10] t (advance t .x14 65536 (address l.actualEntry 12)) := by
  apply stepAlu h f (by decide) (show expandedAt 10 = some (2, .UTYPE (16, r 14, .LUI)) from rfl) pc (by decide)
  · intro q hp
    simp only [observed, run_bind, hp, run_pure]
    exact congrArg (fun a => EStateM.Result.ok a q) (width_at h (i := 10) (by decide) rfl)
  · intros; rfl

theorem stepParity {l s} (h : Loaded l s) {t : RAMMachine} (n : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 18))
    (reg : t.regs.get? .x13 = some n) :
    Executes [event (key l s) 18] t (advance t .x14 (n &&& 1) (address l.actualEntry 22)) := by
  apply stepAlu h f (by decide) (show expandedAt 18 = some (4, .ITYPE (1, r 13, r 14, .ANDI)) from rfl) pc (by decide)
  · intro q hp
    simp only [observed, run_bind, hp, run_pure]
    have wx := width_at h (i := 18) (w := 4) (rd := none) (wr := none) (by decide) rfl
    simpa only [or_true, if_true] using congrArg (fun a => EStateM.Result.ok a q) wx
  · intro q hq; subst q
    have rr := inStage t (address l.actualEntry 22) .x13 n (by decide) reg
    have read : (rX_bits (r 13)).run (put t .nextPC (address l.actualEntry 22)) = .ok n (put t .nextPC (address l.actualEntry 22)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ rr]
    simp only [scalar, execute_ITYPE, run_bind, read, run_pure]
    rfl

theorem stepShift {l s} (h : Loaded l s) {t : RAMMachine} (n : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 32))
    (reg : t.regs.get? .x14 = some n) :
    Executes [event (key l s) 32] t (advance t .x14 (n <<< 8) (address l.actualEntry 34)) := by
  apply stepAlu h f (by decide) (show expandedAt 32 = some (2, .SHIFTIOP (8, r 14, r 14, .SLLI)) from rfl) pc (by decide)
  · intro q hp
    simp only [observed, run_bind, hp, run_pure]
    exact congrArg (fun a => EStateM.Result.ok a q) (width_at h (i := 32) (by decide) rfl)
  · intro q hq; subst q
    have rr := inStage t (address l.actualEntry 34) .x14 n (by decide) reg
    have read : (rX_bits (r 14)).run (put t .nextPC (address l.actualEntry 34)) = .ok n (put t .nextPC (address l.actualEntry 34)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ rr]
    simp only [scalar, execute_SHIFTIOP, run_bind, read, run_pure]
    rfl

theorem stepOr {l s} (h : Loaded l s) {t : RAMMachine} (a b : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 34))
    (ra : t.regs.get? .x14 = some a) (rb : t.regs.get? .x15 = some b) :
    Executes [event (key l s) 34] t (advance t .x14 (a ||| b) (address l.actualEntry 36)) := by
  apply stepAlu h f (by decide) (show expandedAt 34 = some (2, .RTYPE (r 15, r 14, r 14, .OR)) from rfl) pc (by decide)
  · intro q hp
    simp only [observed, run_bind, hp, run_pure]
    exact congrArg (fun a => EStateM.Result.ok a q) (width_at h (i := 34) (by decide) rfl)
  · intro q hq; subst q
    let q := put t .nextPC (address l.actualEntry 36)
    have r14 : (rX_bits (r 14)).run q = .ok a q := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read q .x14 _ (inStage t _ _ _ (by decide) ra)]
    have r15 : (rX_bits (r 15)).run q = .ok b q := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read q .x15 _ (inStage t _ _ _ (by decide) rb)]
    change (execute_RTYPE (r 15) (r 14) (r 14) .OR).run q = _
    simp only [execute_RTYPE, run_bind, r14, r15, run_pure]
    rfl

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 68)) :
    Executes [event (key l s) 68] t (setPCs t (address l.actualEntry 72)) := by
  let staged := put t .nextPC (address l.actualEntry 70)
  have p0 : staged.regs.get? .PC = some (address l.actualEntry 68) :=
    inStage t (address l.actualEntry 70) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have target : address l.actualEntry 68 + sign_extend (m := 64) (4 : BitVec 21) = address l.actualEntry 72 := by
    rw [show sign_extend (m := 64) (4 : BitVec 21) = BitVec.ofNat 64 4 by decide, nextAddress]
  have edge := permit_jump staged (address l.actualEntry 72) (alignedSite h 72 (by decide)) (zca_of_frame f' h.misa)
  have step : (execute_JAL 4 (r 0)).run staged = .ok (.Retire_Success ())
      (put staged .nextPC (address l.actualEntry 72)) := by
    have zeroWrite (q : RAMMachine) : (wX_bits (r 0) (address l.actualEntry 70)).run q = .ok () q := rfl
    simp only [execute_JAL, run_bind, run_pure, run_read staged .PC _ p0,
      show (get_next_pc ()).run staged = .ok (address l.actualEntry 70) staged from run_read _ .nextPC _ (read_put _ _ _)]
    change _ = _
    rw [target, edge]
    simp only [run_bind, run_pure, zeroWrite]
  have obs : (observed 2 (.JAL (4, r 0))).run t = .ok (event (key l s) 68) t := by
    have read : (get_arch_pc ()).run t = .ok (address l.actualEntry 68) t := run_read _ _ _ pc
    simp only [observed, run_bind, read, run_pure]
    exact congrArg (fun a => EStateM.Result.ok a t) (width_at h (i := 68) (by decide) rfl)
  have result := ordinaryStep h f (i := 68) (by decide) pc (by rfl) obs
    (after := put staged .nextPC (address l.actualEntry 72))
    (by rw [nextAddress]; exact step) (read_put _ _ _)
  exact .next pc (by simpa only [staged, setPCs, overwriteNext] using result) (.stop _)

end Quic.SigalgsOk.RISCV64
