import Expected.QuicLowSRISCV64Baseline
import Proofs.QuicLowSRISCV64Decode
import Proofs.RISCV64StableRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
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
  have transport := fetchGranules_of_frame h.stable frame (address l.actualEntry offset)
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

theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.translationMode
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    ⟨mode, h.stable.userMode s.machine t mode frame.1 atMode⟩⟩
theorem nextAddress (b : Address) (i j : Nat) :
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

theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    {e : Access} (observation : (observed ins).run t = .ok e t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some e) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]


theorem singleRegister {l s} (h : Loaded l s) {t : RAMMachine}
    {i : Nat} {ins : instruction} (reg : Register) (v : RegisterType reg)
    (notNext : reg ≠ .nextPC) (fr : ProtectedFrame s.footprint s.machine t)
    (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, ins))
    (read : Option (Address × Nat))
    (obs : (observed ins).run t = .ok ⟨address l.actualEntry i, read, none⟩ t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok (.Retire_Success ()) (put (put t .nextPC (address l.actualEntry (i+4))) reg v)) :
    Executes [⟨address l.actualEntry i, read, none⟩] t (advance t reg v (address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  apply ordinaryStep h fr member pc enc obs
  · rwa [nextAddress]
  · exact (read_put_other _ _ _ _ (Ne.symm notNext)).trans (read_put _ _ _)


def event (base : Address) (i : Nat) : Access := ⟨address base i, none, none⟩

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

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat} {delta : BitVec 21}
    (f : ProtectedFrame s.footprint s.machine t)
    (sourceSite : i ∈ sites) (target : j ∈ sites)
    (encoding : expandedAt i = some (4, .JAL (delta, r 0)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (targetEq : address l.actualEntry i + sign_extend (m := 64) delta = address l.actualEntry j) :
    Executes [event l.actualEntry i] t (setPCs t (address l.actualEntry j)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have hpc := inStage t (address l.actualEntry (i+4)) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) delta) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h j target
  have effect := jumpEffect staged (address l.actualEntry i) (address l.actualEntry (i+4)) delta
    hpc (read_put _ _ _) aligned (zca_of_frame f' h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.JAL (delta, r 0))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f sourceSite pc encoding seen
    (after := put staged .nextPC (address l.actualEntry j))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : i = 184 ∨ i = 192)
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



/-- Writable integer registers used by this routine. -/
inductive UsedReg : BitVec 5 → Register → Prop where
  | x5 : UsedReg 5 .x5
  | x10 : UsedReg 10 .x10
  | x11 : UsedReg 11 .x11
  | x12 : UsedReg 12 .x12
  | x13 : UsedReg 13 .x13
  | x14 : UsedReg 14 .x14
  | x15 : UsedReg 15 .x15
  | x16 : UsedReg 16 .x16
  | x17 : UsedReg 17 .x17

theorem UsedReg.width {n reg} (h : UsedReg n reg) : RegisterType reg = Address := by
  cases h <;> rfl

theorem UsedReg.scratch {n reg} (h : UsedReg n reg) : ScratchRegister reg := by
  cases h <;> simp [ScratchRegister]

theorem UsedReg.notNext {n reg} (h : UsedReg n reg) : reg ≠ .nextPC := by
  cases h <;> decide

theorem UsedReg.read {n reg} (h : UsedReg n reg) (s : RAMMachine) (v : Address)
    (known : s.regs.get? reg = some (h.width.symm ▸ v)) :
    (rX_bits (r n)).run s = .ok v s := by
  cases h <;> simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] <;>
    exact run_read _ _ _ known

theorem UsedReg.write {n reg} (h : UsedReg n reg) (s : RAMMachine) (v : Address) :
    (wX_bits (r n) v).run s = .ok () (put s reg (h.width.symm ▸ v)) := by
  cases h <;> rfl

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (d : UsedReg dst reg)
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .ITYPE (imm, r src, r dst, .ADDI)))
    (value : Address)
    (rx : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok value (put t .nextPC (address l.actualEntry (i+4)))) :
    Executes [event l.actualEntry i] t
      (advance t reg (d.width.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+4))) := by
  apply singleRegister h reg _ d.notNext fr site pc enc none
  · have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, run_pure]
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, rx]
    rw [d.write]
    rfl

theorem stepRegister {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {src1 src2 dst : BitVec 5} {reg : Register} {op : rop} (d : UsedReg dst reg)
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .RTYPE (r src2, r src1, r dst, op)))
    (x y result : Address)
    (rx : (rX_bits (r src1)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok x (put t .nextPC (address l.actualEntry (i+4))))
    (ry : (rX_bits (r src2)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok y (put t .nextPC (address l.actualEntry (i+4))))
    (value : (match op with
      | .ADD => x + y | .SUB => x - y | .OR => x ||| y
      | .SLT => zero_extend (bool_to_bit (zopz0zI_s x y)) | _ => result) = result)
    (supported : op = .ADD ∨ op = .SUB ∨ op = .OR ∨ op = .SLT) :
    Executes [event l.actualEntry i] t
      (advance t reg (d.width.symm ▸ result) (address l.actualEntry (i+4))) := by
  apply singleRegister h reg _ d.notNext fr site pc enc none
  · have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, run_pure]
  · rcases supported with rfl | rfl | rfl | rfl <;> dsimp at value <;> subst result <;>
      simp only [scalar, execute_RTYPE, run_bind, run_pure, rx, ry]
    all_goals rw [d.write]
    all_goals rfl


theorem grantFromFrame {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s t : RAMMachine} (stable : StableOrdinaryRAM s mapping footprint scope)
    {a : Address} {w : Nat} (frame : ProtectedFrame footprint s t)
    (inside : scope a w (.Load .Data)) (grant : ReadGrant mapping s a w) :
    ReadGrant mapping t a w :=
  ⟨stable.transformLoad s t a frame.1 grant.unmasked,
    stable.transport s t a w _ frame.1 frame.2 inside grant.granted⟩

theorem stepWordLoad {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {src dst : BitVec 5} {reg : Register} {imm : BitVec 12} (d : UsedReg dst reg)
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .LOAD (imm, r src, r dst, false, 8)))
    (pointer : Address)
    (rx : (rX_bits (r src)).run t = .ok pointer t)
    (read : (vmem_read (r src) (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run
      (put t .nextPC (address l.actualEntry (i+4))) =
      .ok (.Ok (mappedBytes s.mapping (pointer + sign_extend (m := 64) imm) 8))
        (put t .nextPC (address l.actualEntry (i+4)))) :
    let a := pointer + sign_extend (m := 64) imm
    Executes [⟨address l.actualEntry i, some (a, 8), none⟩] t
      (advance t reg (d.width.symm ▸ mappedBytes s.mapping a 8) (address l.actualEntry (i+4))) := by
  apply singleRegister h reg _ d.notNext fr site pc enc
  · have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, rx, run_pure]
    rfl
  · let staged := put t .nextPC (address l.actualEntry (i+4))
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged =
        .ok () staged := rfl
    change (execute_LOAD imm (r src) (r dst) false 8).run staged = _
    simp only [execute_LOAD, run_bind]
    rw [width]
    dsimp only
    erw [read]
    have same (v : Address) : extend_value (k_n := 64) false v = v := by
      simp [extend_value, sign_extend, Sail.BitVec.signExtend]
    change (wX_bits (r dst) (extend_value false (mappedBytes s.mapping
        (pointer + sign_extend (m := 64) imm) 8)) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [same, run_bind, d.write]
    rfl

theorem stepByteLoad {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {src dst : BitVec 5}
    {reg : Register} (d : UsedReg dst reg) (fr : ProtectedFrame s.footprint s.machine t)
    (site : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .LOAD (0, r src, r dst, true, 1))) (pointer : Address)
    (rx : (rX_bits (r src)).run t = .ok pointer t)
    (rx' : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok pointer (put t .nextPC (address l.actualEntry (i+4))))
    (grant : ReadGrant s.mapping (put t .nextPC (address l.actualEntry (i+4))) pointer 1) :
    Executes [⟨address l.actualEntry i, some (pointer, 1), none⟩] t
      (advance t reg (d.width.symm ▸ (s.mapping.byteAt pointer).zeroExtend 64)
        (address l.actualEntry (i+4))) := by
  let q := put t .nextPC (address l.actualEntry (i+4))
  have fq := frame_trans fr (frame_put _ _ .nextPC (address l.actualEntry (i+4)) (by simp [ScratchRegister]))
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h fq
  have vmem := registerWidth1Read (r src) (off := 0) rx'
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r src) 0 1 (.Load .Data) false false false).run q =
      .ok (.Ok (s.mapping.byteAt pointer)) q := by
    simpa [mappedBytes, address] using vmem
  apply singleRegister h reg _ d.notNext fr site pc enc
  · have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, rx, run_pure]
    simp [show sign_extend (m := 64) (0#12) = 0 by decide]
  · change (execute_LOAD 0 (r src) (r dst) true 1).run q = _
    have w : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
       "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    simp only [execute_LOAD, run_bind, w]
    erw [rd]
    change (wX_bits (r dst) ((s.mapping.byteAt pointer).zeroExtend 64) >>= fun _ =>
      pure RETIRE_SUCCESS).run q = _
    rw [run_bind, d.write]
    rfl


theorem stepUpper {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {dst : BitVec 5} {reg : Register} {imm : BitVec 20} (d : UsedReg dst reg)
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .UTYPE (imm, r dst, .AUIPC))) :
    Executes [event l.actualEntry i] t
      (advance t reg (d.width.symm ▸ (address l.actualEntry i +
        sign_extend (m := 64) (imm ++ 0#12))) (address l.actualEntry (i+4))) := by
  apply singleRegister h reg _ d.notNext fr site pc enc none
  · have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, run_pure]
  · have known := inStage t (address l.actualEntry (i+4)) .PC _ (by decide) pc
    have readPC : (get_arch_pc ()).run (put t .nextPC (address l.actualEntry (i+4))) =
        .ok (address l.actualEntry i) (put t .nextPC (address l.actualEntry (i+4))) :=
      run_read _ _ _ known
    simp only [scalar, execute_UTYPE, run_bind, readPC, run_pure]
    rw [d.write]
    rfl

private theorem storedByte (data : Address) :
    BitVec.setWidth 8 (Sail.BitVec.extractLsb data 7 0) = data.setWidth 8 := by
  dsimp [Sail.BitVec.extractLsb]
  bv_normalize

theorem stepByteStore {l s} (h : Loaded l s) {t : RAMMachine}
    {i : Nat} {src dst : BitVec 5}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .STORE (0, r src, r dst, 1)))
    (ptr physical data : Address)
    (addressReg : (rX_bits (r dst)).run t = .ok ptr t)
    (addrStaged : (rX_bits (r dst)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok ptr (put t .nextPC (address l.actualEntry (i+4))))
    (dataStaged : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok data (put t .nextPC (address l.actualEntry (i+4))))
    (grant : OrdinaryByteWrite (put t .nextPC (address l.actualEntry (i+4))) ptr physical) :
    Executes [⟨address l.actualEntry i, none, some (ptr, 1)⟩] t
      (setPCs (patchRAM t physical (data.setWidth 8)) (address l.actualEntry (i+4))) := by
  let q := put t .nextPC (address l.actualEntry (i+4))
  let b := data.setWidth 8
  have write := registerByteWrite (off := 0) (r dst) addrStaged (by simpa using grant) b
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.STORE (0, r src, r dst, 1))).run t =
      .ok ⟨address l.actualEntry i, none, some (ptr, 1)⟩ t := by
    simp only [observed, run_bind, readPC, addressReg, run_pure]
    simp [show sign_extend (m := 64) (0#12) = 0 by decide]
  have effect : (scalar (.STORE (0, r src, r dst, 1))).run q =
      .ok (.Retire_Success ()) (patchRAM q physical b) := by
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run q = .ok () q := rfl
    change (execute_STORE 0 (r src) (r dst) 1).run q = _
    have source : (rX_bits (r src)).run q = .ok data q := dataStaged
    simp only [execute_STORE, run_bind, width, source, run_pure]
    have bits : BitVec.setWidth 8 (Sail.BitVec.extractLsb data 7 0) = b := storedByte data
    have write' : (vmem_write (r dst) (sign_extend (m := 64) (0 : BitVec 12)) 1
        (BitVec.setWidth (8 * 1) (Sail.BitVec.extractLsb data (Int.toNat ((Int.ofNat 1)*8-1)) 0))
        (.Store .Data) false false false).run q =
        .ok (.Ok true) (patchRAM q physical b) := by
      change (vmem_write (r dst) (sign_extend (m := 64) (0 : BitVec 12)) 1
        (BitVec.setWidth 8 (Sail.BitVec.extractLsb data 7 0))
        (.Store .Data) false false false).run q = _
      rw [bits, show sign_extend (m := 64) (0 : BitVec 12) = 0 by decide]
      exact write
    erw [write']
    rfl
  have atNext : (patchRAM q physical b).regs.get? .nextPC =
      some (address l.actualEntry (i+4)) := read_put _ _ _
  have exec := ordinaryStep h fr site pc enc seen (by rw [nextAddress]; exact effect) atNext
  exact .next pc exec (.stop _)

end Quic.LowS.RISCV64
