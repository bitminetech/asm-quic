import Expected.QuicDerTakeRISCV64Baseline
import Proofs.QuicDerTakeRISCV64Decode
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerTake.RISCV64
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
  | saveOutput : AddAt 0 4 0 13 6 .x6
  | installOutput : AddAt 8 4 0 6 12 .x12
  | minHeader : AddAt 12 4 2 0 17 .x17
  | tagMask : AddAt 32 4 31 0 16 .x16
  | shortStart : AddAt 52 4 2 0 16 .x16
  | shortLimit : AddAt 56 4 128 0 17 .x17
  | longOne : AddAt 64 4 129 0 17 .x17
  | longTwo : AddAt 72 4 130 0 17 .x17
  | minLongTwo : AddAt 80 4 4 0 17 .x17
  | longTwoStart : AddAt 108 4 4 0 16 .x16
  | minLongOne : AddAt 116 4 3 0 17 .x17
  | minLength : AddAt 128 4 128 0 17 .x17
  | longOneStart : AddAt 136 4 3 0 16 .x16
  | accept : AddAt 160 4 0 0 10 .x10
  | reject : AddAt 168 4 2 0 10 .x10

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
    (pc : t.regs.get? .PC = some (address l.actualEntry 112)) :
    Executes [event l.actualEntry 112] t (setPCs t (address l.actualEntry 140)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 116)
  let target := address l.actualEntry 140
  have hpc := inStage t (address l.actualEntry 116) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 112 + sign_extend (m := 64) (28#21) = target := by
    change l.actualEntry + 112 + (28 : Address) = l.actualEntry + 140
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 112 + sign_extend (m := 64) (28#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 140 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 112) (address l.actualEntry 116) (28#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f' h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 112) t := run_read _ _ _ pc
  have seen : (observed (.JAL (28, r 0))).run t = .ok (event l.actualEntry 112) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 4) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : i = 164 ∨ i = 172)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event l.actualEntry i] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i + 4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry (i + 4)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have member : i ∈ sites := by cases site <;> subst i <;> decide
  have encoding : expandedAt i = some (4, .JALR (0, r 1, r 0)) := by cases site <;> subst i <;> rfl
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
    (pc : t.regs.get? .PC = some (address l.actualEntry 4))
    (ptr : t.regs.get? .x12 = some s.countPointer) :
    Executes [readAt l.actualEntry 4 s.countPointer 8] t
      (advance t .x13 (mappedBytes s.mapping s.countPointer 8) (address l.actualEntry 8)) := by
  let staged := put t .nextPC (address l.actualEntry 8)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) h.countRead
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 12)).run staged = .ok s.countPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x12 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWordRead (r 12) (off := 0) src
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (by simpa [key] using h.geometry.countAligned)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 4) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.countPointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.LOAD (0, r 12, r 13, false, 8))).run t =
      .ok (readAt l.actualEntry 4 s.countPointer 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 4) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact executeWord staged _ 12 13 .x13 rfl (by simpa using value) rfl
  · exact (read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepExpectedLoad {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 40))
    (ptr : t.regs.get? .x11 = some s.tagPointer) :
    Executes [readAt l.actualEntry 40 s.tagPointer 8] t
      (advance t .x5 (mappedBytes s.mapping s.tagPointer 8) (address l.actualEntry 44)) := by
  let staged := put t .nextPC (address l.actualEntry 44)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) h.tagRead
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 11)).run staged = .ok s.tagPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWordRead (r 11) (off := 0) src
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (by simpa [key] using h.geometry.tagAligned)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 40) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 11)).run t = .ok s.tagPointer t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ ptr]
  have observation : (observed (.LOAD (0, r 11, r 5, false, 8))).run t =
      .ok (readAt l.actualEntry 40 s.tagPointer 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 40) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact executeWord staged _ 11 5 .x5 rfl (by simpa using value) rfl
  · exact (read_put_other _ .x5 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte0At12 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 0 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 20))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 20 (address s.span 0) 1] t
      (advance t .x14 ((s.mapping.byteAt (address s.span 0)).zeroExtend 64) (address l.actualEntry 24)) := by
  let staged := put t .nextPC (address l.actualEntry 24)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inr ⟨0, inSpan, rfl, rfl⟩)⟩) (h.spanRead 0 inSpan)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 0) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span 0))) staged := by
    simpa [mappedBytes, address] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 20) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 20 (address s.span 0) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 20) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 14) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x14 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte1At32 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 1 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 48))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 48 (address s.span 1) 1] t
      (advance t .x15 ((s.mapping.byteAt (address s.span 1)).zeroExtend 64) (address l.actualEntry 52)) := by
  let staged := put t .nextPC (address l.actualEntry 52)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inr ⟨1, inSpan, rfl, rfl⟩)⟩) (h.spanRead 1 inSpan)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 1) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 1 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span 1))) staged := by
    simpa [mappedBytes, address] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 48) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (1, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 48 (address s.span 1) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (1#12) = 1 by decide]
  have decoded := decodedSite h f (offset := 48) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 1 (r 10) (r 15) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x15 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte2At72 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 2 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 88))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 88 (address s.span 2) 1] t
      (advance t .x15 ((s.mapping.byteAt (address s.span 2)).zeroExtend 64) (address l.actualEntry 92)) := by
  let staged := put t .nextPC (address l.actualEntry 92)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inr ⟨2, inSpan, rfl, rfl⟩)⟩) (h.spanRead 2 inSpan)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 2) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 2 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span 2))) staged := by
    simpa [mappedBytes, address] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 88) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (2, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 88 (address s.span 2) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (2#12) = 2 by decide]
  have decoded := decodedSite h f (offset := 88) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 2 (r 10) (r 15) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x15 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte2At108 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 2 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 124))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 124 (address s.span 2) 1] t
      (advance t .x15 ((s.mapping.byteAt (address s.span 2)).zeroExtend 64) (address l.actualEntry 128)) := by
  let staged := put t .nextPC (address l.actualEntry 128)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inr ⟨2, inSpan, rfl, rfl⟩)⟩) (h.spanRead 2 inSpan)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 2) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 2 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span 2))) staged := by
    simpa [mappedBytes, address] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 124) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (2, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 124 (address s.span 2) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (2#12) = 2 by decide]
  have decoded := decodedSite h f (offset := 124) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 2 (r 10) (r 15) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x15 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte3At80 {l s} (h : Loaded l s) {t : RAMMachine} (inSpan : 3 < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 96))
    (ptr : t.regs.get? .x10 = some s.span) :
    Executes [readAt l.actualEntry 96 (address s.span 3) 1] t
      (advance t .x17 ((s.mapping.byteAt (address s.span 3)).zeroExtend 64) (address l.actualEntry 100)) := by
  let staged := put t .nextPC (address l.actualEntry 100)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr (Or.inr ⟨3, inSpan, rfl, rfl⟩)⟩) (h.spanRead 3 inSpan)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok s.span staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 3) src
    (by exact grant.unmasked) m mode hm mp user hmode (by exact grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 3 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span 3))) staged := by
    simpa [mappedBytes, address] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 96) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok s.span t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (3, r 10, r 13, true, 1))).run t =
      .ok (readAt l.actualEntry 96 (address s.span 3) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, address, show sign_extend (m := 64) (3#12) = 3 by decide]
  have decoded := decodedSite h f (offset := 96) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 3 (r 10) (r 17) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x17 .nextPC _ (by decide)).trans (read_put _ _ _)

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
    (pc : t.regs.get? .PC = some (address l.actualEntry 148))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x14 = some v) :
    Executes [writeAt l.actualEntry 148 (address s.output 0) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 152)) (address (s.physicalAt s.output) 0) v)
        .PC (address l.actualEntry 152)) := by
  let staged := put t .nextPC (address l.actualEntry 152)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 148) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r 14, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 148 (address s.output 0) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 148) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 14)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x14 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.stableWrite.transport _ _ _ _ f' (h.store 0 (by decide))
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
    (pc : t.regs.get? .PC = some (address l.actualEntry 152))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x16 = some v) :
    Executes [writeAt l.actualEntry 152 (address s.output 8) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 156)) (address (s.physicalAt s.output) 8) v)
        .PC (address l.actualEntry 156)) := by
  let staged := put t .nextPC (address l.actualEntry 156)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 152) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (8, r 16, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 152 (address s.output 8) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (8#12) = 8 by decide]
  have decoded := decodedSite h f (offset := 152) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 16)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x16 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.stableWrite.transport _ _ _ _ f' (h.store 1 (by decide))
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
    (pc : t.regs.get? .PC = some (address l.actualEntry 156))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x17 = some v) :
    Executes [writeAt l.actualEntry 156 (address s.output 16) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 160)) (address (s.physicalAt s.output) 16) v)
        .PC (address l.actualEntry 160)) := by
  let staged := put t .nextPC (address l.actualEntry 160)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 156) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (16, r 17, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 156 (address s.output 16) 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, address, show sign_extend (m := 64) (16#12) = 16 by decide]
  have decoded := decodedSite h f (offset := 156) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    have reg : (rX_bits (r 17)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read staged .x17 _ (inStage t _ _ _ (by decide) data)]
    have wr := h.stableWrite.transport _ _ _ _ f' (h.store 2 (by decide))
    have alignment : (s.output + sign_extend (m := 64) (16#12)).toNat % 8 = 0 := by
      have h0 : s.output.toNat % 8 = 0 := h.geometry.outputAligned
      rw [show sign_extend (m := 64) (16#12) = 16 by decide]
      change ((s.output.toNat + 16) % 18446744073709551616) % 8 = 0
      omega
    exact store64_mapped staged s.output _ v (r 17) 16 wr alignment
      (inStage t _ _ _ (by decide) ptr) reg
  · exact read_put _ _ _

theorem stepTagMask {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 28))
    (a : Address)
    (h14 : t.regs.get? .x14 = some a) :
    Executes [event l.actualEntry 28] t
      (advance t .x17 (a &&& 31) (address l.actualEntry 32)) := by
  let staged := put t .nextPC (address l.actualEntry 32)
  have r14 : (rX_bits (r 14)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x14 _ (inStage t _ _ _ (by decide) h14)]
  refine stepValue h (i := 28) (width := 4) (ins := (.ITYPE (31, r 14, r 17, .ANDI))) .x17 _ (by decide)
    f (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_ITYPE 31 (r 14) (r 17) .ANDI).run staged = _
    simp only [execute_ITYPE, run_bind, r14, run_pure]
    rfl

theorem stepLengthShift {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 100))
    (a : Address)
    (h15 : t.regs.get? .x15 = some a) :
    Executes [event l.actualEntry 100] t
      (advance t .x15 (a <<< 8) (address l.actualEntry 104)) := by
  let staged := put t .nextPC (address l.actualEntry 104)
  have r15 : (rX_bits (r 15)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x15 _ (inStage t _ _ _ (by decide) h15)]
  refine stepValue h (i := 100) (width := 4) (ins := (.SHIFTIOP (8, r 15, r 15, .SLLI))) .x15 _ (by decide)
    f (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, r15, run_pure]
    rfl

theorem stepLengthOr {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 104))
    (a b : Address)
    (h15 : t.regs.get? .x15 = some a)
    (h17 : t.regs.get? .x17 = some b) :
    Executes [event l.actualEntry 104] t
      (advance t .x15 (a ||| b) (address l.actualEntry 108)) := by
  let staged := put t .nextPC (address l.actualEntry 108)
  have r15 : (rX_bits (r 15)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x15 _ (inStage t _ _ _ (by decide) h15)]
  have r17 : (rX_bits (r 17)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x17 _ (inStage t _ _ _ (by decide) h17)]
  refine stepValue h (i := 104) (width := 4) (ins := (.RTYPE (r 17, r 15, r 15, .OR))) .x15 _ (by decide)
    f (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_RTYPE (r 17) (r 15) (r 15) .OR).run staged = _
    simp only [execute_RTYPE, run_bind, r15, r17, run_pure]
    rfl

theorem stepTotal {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 140))
    (a b : Address)
    (h16 : t.regs.get? .x16 = some a)
    (h15 : t.regs.get? .x15 = some b) :
    Executes [event l.actualEntry 140] t
      (advance t .x17 (a + b) (address l.actualEntry 144)) := by
  let staged := put t .nextPC (address l.actualEntry 144)
  have r16 : (rX_bits (r 16)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x16 _ (inStage t _ _ _ (by decide) h16)]
  have r15 : (rX_bits (r 15)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x15 _ (inStage t _ _ _ (by decide) h15)]
  refine stepValue h (i := 140) (width := 4) (ins := (.RTYPE (r 15, r 16, r 17, .ADD))) .x17 _ (by decide)
    f (by decide) pc rfl ?_ ?_
  · simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  · change (execute_RTYPE (r 15) (r 16) (r 17) .ADD).run staged = _
    simp only [execute_RTYPE, run_bind, r16, r15, run_pure]
    rfl


end Quic.DerTake.RISCV64
