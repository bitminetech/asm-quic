import Expected.QuicPbKeyRISCV64Baseline
import Proofs.QuicPbKeyRISCV64Decode
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.PbKey.RISCV64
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
  | minHeader : AddAt 2 2 4 0 16 .x16
  | typeKey : AddAt 12 2 8 0 17 .x17
  | varintLimit : AddAt 22 4 128 0 17 .x17
  | dataKey : AddAt 34 2 18 0 5 .x5
  | remaining : AddAt 48 2 (-4) 11 11 .x11
  | accept : AddAt 62 2 0 0 10 .x10
  | reject : AddAt 66 2 2 0 10 .x10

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

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : i = 64 ∨ i = 68)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event l.actualEntry i] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i + 2))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry (i + 2)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have member : i ∈ sites := by cases site <;> subst i <;> decide
  have encoding : expandedAt i = some (2, .JALR (0, r 1, r 0)) := by cases site <;> subst i <;> rfl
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

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i target : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (4, .BTYPE (delta, r a, r b, rel)))
    (targetSite : target ∈ sites)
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

theorem stepLengthLoad {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 0))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x11 = some s.countPointer) :
    Executes [readAt l.actualEntry 0 s.countPointer 8] t
      (advance t .x11 (word s s.countPointer) (address l.actualEntry 2)) := by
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
  have observation : (observed (.LOAD (0, r 11, r 11, false, 8))).run t =
      .ok (readAt l.actualEntry 0 s.countPointer 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 0) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have mapped : mappedBytes (liveMapping s staged) s.countPointer 8 = word s s.countPointer := by
      have eq : (liveMapping s staged).byteAt = (liveMapping s s.machine).byteAt := by
        funext a
        simp [liveMapping, liveByte, staged, put, mem]
      unfold word
      simp only [mappedBytes, eq]
    exact executeWord staged _ 11 11 .x11 rfl (by simpa [mapped] using value) rfl
  · exact (read_put_other _ .x11 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepHeader0 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 0 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 8))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 8 (address s.span 0) 1] t
      (advance t .x13 ((before s (address s.span 0)).zeroExtend 64) (address l.actualEntry 12)) := by
  let staged := put t .nextPC (address l.actualEntry 12)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' 0 inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 0) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span 0))) staged := by
    simpa [mappedBytes, address, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 8) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 8 (address s.span 0) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 8) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 13) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepHeader1 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 1 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 18))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 18 (address s.span 1) 1] t
      (advance t .x14 ((before s (address s.span 1)).zeroExtend 64) (address l.actualEntry 22)) := by
  let staged := put t .nextPC (address l.actualEntry 22)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' 1 inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 1) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 1 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span 1))) staged := by
    simpa [mappedBytes, address, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 18) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (1, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 18 (address s.span 1) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (1#12) = 1 by decide]
  have decoded := decodedSite h f (offset := 18) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 1 (r 10) (r 14) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x14 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepHeader2 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 2 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 30))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 30 (address s.span 2) 1] t
      (advance t .x13 ((before s (address s.span 2)).zeroExtend 64) (address l.actualEntry 34)) := by
  let staged := put t .nextPC (address l.actualEntry 34)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' 2 inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 2) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 2 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span 2))) staged := by
    simpa [mappedBytes, address, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 30) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (2, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 30 (address s.span 2) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (2#12) = 2 by decide]
  have decoded := decodedSite h f (offset := 30) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 2 (r 10) (r 13) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepHeader3 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 3 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 40))
    (mem : t.mem = s.machine.mem)
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 40 (address s.span 3) 1] t
      (advance t .x15 ((before s (address s.span 3)).zeroExtend 64) (address l.actualEntry 44)) := by
  let staged := put t .nextPC (address l.actualEntry 44)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.spanRead staged f' 3 inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 3) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 3 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (before s (address s.span 3))) staged := by
    simpa [mappedBytes, address, liveMapping, liveByte, before, staged, put, mem] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 40) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (3, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 40 (address s.span 3) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (3#12) = 3 by decide]
  have decoded := decodedSite h f (offset := 40) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 3 (r 10) (r 15) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x15 .nextPC _ (by decide)).trans (read_put _ _ _)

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

theorem stepStore0 {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 54))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x14 = some v) :
    Executes [writeAt l.actualEntry 54 (address s.output 0) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 56)) (address (s.physicalAt s.output) 0) v)
        .PC (address l.actualEntry 56)) := by
  let staged := put t .nextPC (address l.actualEntry 56)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 54) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r 14, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 54 (address s.output 0) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 54) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 14)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x14 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.store staged f' 0 (by decide)
    have alignment : (s.output + sign_extend (m := 64) (0#12)).toNat % 8 = 0 := by
      have h0 : s.output.toNat % 8 = 0 := h.geometry.outputAligned
      rw [show sign_extend (m := 64) (0#12) = 0 by decide]
      change ((s.output.toNat + 0) % 18446744073709551616) % 8 = 0
      omega
    exact store64_mapped staged s.output _ v (r 14) 0 wr alignment
      (inStage t _ _ _ (by decide) ptr) reg
  · exact read_put _ _ _

theorem stepStore1 {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 56))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x16 = some v) :
    Executes [writeAt l.actualEntry 56 (address s.output 8) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 60)) (address (s.physicalAt s.output) 8) v)
        .PC (address l.actualEntry 60)) := by
  let staged := put t .nextPC (address l.actualEntry 60)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 56) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (8, r 16, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 56 (address s.output 8) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (8#12) = 8 by decide]
  have decoded := decodedSite h f (offset := 56) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 16)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x16 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.store staged f' 1 (by decide)
    have alignment : (s.output + sign_extend (m := 64) (8#12)).toNat % 8 = 0 := by
      have h0 : s.output.toNat % 8 = 0 := h.geometry.outputAligned
      rw [show sign_extend (m := 64) (8#12) = 8 by decide]
      change ((s.output.toNat + 8) % 18446744073709551616) % 8 = 0
      omega
    exact store64_mapped staged s.output _ v (r 16) 8 wr alignment
      (inStage t _ _ _ (by decide) ptr) reg
  · exact read_put _ _ _

theorem stepStore2 {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 60))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x15 = some v) :
    Executes [writeAt l.actualEntry 60 (address s.output 16) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 62)) (address (s.physicalAt s.output) 16) v)
        .PC (address l.actualEntry 62)) := by
  let staged := put t .nextPC (address l.actualEntry 62)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 60) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (16, r 15, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 60 (address s.output 16) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (16#12) = 16 by decide]
  have decoded := decodedSite h f (offset := 60) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 15)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x15 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.store staged f' 2 (by decide)
    have alignment : (s.output + sign_extend (m := 64) (16#12)).toNat % 8 = 0 := by
      have h0 : s.output.toNat % 8 = 0 := h.geometry.outputAligned
      rw [show sign_extend (m := 64) (16#12) = 16 by decide]
      change ((s.output.toNat + 16) % 18446744073709551616) % 8 = 0
      omega
    exact store64_mapped staged s.output _ v (r 15) 16 wr alignment
      (inStage t _ _ _ (by decide) ptr) reg
  · exact read_put _ _ _


end Quic.PbKey.RISCV64
