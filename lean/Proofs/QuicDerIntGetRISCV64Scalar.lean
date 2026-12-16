import Proofs.RISCV64ResidentTriple
import Expected.QuicDerIntGetRISCV64Baseline
import Proofs.QuicDerIntGetRISCV64Decode
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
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
    (frame : ResidentFrame s.footprint s.machine t) {offset : Nat}
    (inside : offset ∈ sites) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  exact fetch_decode _ t _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame.protectedFrame h.misa)
    (landing_disabled_of_frame frame.protectedFrame h.misa h.supervisor h.machineConfig h.mode)
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa)
    (h.fetch t frame offset inside)

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ResidentFrame footprint s (advance s reg value pc) :=
  resident_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ResidentFrame footprint s (setPCs s pc) :=
  resident_trans (resident_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (resident_put footprint _ .PC pc (by simp [ScratchRegister]))

theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ResidentFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.translationMode t frame.1
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    ⟨mode, atMode⟩⟩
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

private theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address}
    (fr : ResidentFrame s.footprint s.machine t) (site : i ∈ sites)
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
  | i4 : AddAt 4 4 8 0 6 .x6
  | i16 : AddAt 16 4 32 0 6 .x6
  | i40 : AddAt 40 4 3 0 5 .x5
  | i56 : AddAt 56 4 2 0 6 .x6
  | i72 : AddAt 72 4 33 0 5 .x5
  | i80 : AddAt 80 4 (-2) 15 15 .x15
  | i88 : AddAt 88 4 2 10 10 .x10
  | i96 : AddAt 96 4 128 0 6 .x6
  | i108 : AddAt 108 4 1 0 7 .x7
  | i128 : AddAt 128 4 32 0 5 .x5
  | i140 : AddAt 140 4 2 14 14 .x14
  | i148 : AddAt 148 4 33 0 5 .x5
  | i156 : AddAt 156 4 1 10 10 .x10
  | i160 : AddAt 160 4 (-1) 16 16 .x16
  | i164 : AddAt 164 4 32 0 15 .x15
  | i180 : AddAt 180 4 1 13 13 .x13
  | i184 : AddAt 184 4 (-1) 15 15 .x15
  | i200 : AddAt 200 4 1 10 10 .x10
  | i204 : AddAt 204 4 1 13 13 .x13
  | i208 : AddAt 208 4 (-1) 16 16 .x16
  | i216 : AddAt 216 4 0 0 10 .x10
  | i228 : AddAt 228 4 0 0 10 .x10
  | i236 : AddAt 236 4 1 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i w imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ResidentFrame s.footprint s.machine t)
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

inductive RegisterOp : Nat → BitVec 5 → BitVec 5 → BitVec 5 → rop → Register → Prop
  | i36 : RegisterOp 36 14 15 15 .SUB .x15
  | i48 : RegisterOp 48 14 10 10 .ADD .x10
  | i136 : RegisterOp 136 16 14 14 .ADD .x14
  | i168 : RegisterOp 168 16 15 15 .SUB .x15

def mathResult (op : rop) (a b : Address) : Address :=
  match op with
  | .ADD => a+b
  | .SUB => a-b
  | _ => 0

theorem stepMath {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {rhs lhs dst : BitVec 5} {op : rop} {reg : Register}
    (site : RegisterOp i rhs lhs dst op reg) (convert : RegisterType reg = Address)
    (fr : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (a b : Address)
    (readA : (rX_bits (r lhs)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok a (put t .nextPC (address l.actualEntry (i+4))))
    (readB : (rX_bits (r rhs)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok b (put t .nextPC (address l.actualEntry (i+4)))) :
    Executes [event l.actualEntry i] t
      (advance t reg (convert.symm ▸ mathResult op a b) (address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .RTYPE (r rhs, r lhs, r dst, op)) := by cases site <;> rfl
  unfold advance
  refine ordinaryStep h fr member pc enc ?_ ?_ ?_
  · simp only [observed, run_bind, readPC, run_pure]
    rfl
  · rw [nextAddress]
    cases site <;> simp only [scalar, execute_RTYPE, run_bind, run_pure, readA, readB, mathResult] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ResidentFrame s.footprint s.machine t)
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

inductive BranchAt : Nat → Nat → Nat → BitVec 13 → BitVec 5 → BitVec 5 → bop → Prop
  | i8 : BranchAt 8 4 236 228 6 5 .BLTU
  | i20 : BranchAt 20 4 236 216 6 5 .BLTU
  | i32 : BranchAt 32 4 224 192 14 15 .BLTU
  | i44 : BranchAt 44 4 224 180 5 15 .BLTU
  | i60 : BranchAt 60 4 224 164 6 5 .BNE
  | i68 : BranchAt 68 4 224 156 0 16 .BEQ
  | i76 : BranchAt 76 4 224 148 16 5 .BLTU
  | i84 : BranchAt 84 4 224 140 16 15 .BLTU
  | i100 : BranchAt 100 4 224 124 6 5 .BGEU
  | i104 : BranchAt 104 4 128 24 0 5 .BNE
  | i112 : BranchAt 112 4 224 112 7 16 .BEQ
  | i120 : BranchAt 120 4 224 104 6 5 .BLTU
  | i132 : BranchAt 132 4 224 92 16 5 .BLTU
  | i152 : BranchAt 152 4 164 12 5 16 .BNE
  | i172 : BranchAt 172 4 192 20 0 15 .BEQ
  | i188 : BranchAt 188 4 176 (-12) 0 15 .BNE
  | i212 : BranchAt 212 4 192 (-20) 0 16 .BNE

def branchTest (test : bop) (lhs rhs : Address) : Bool :=
  match test with
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | _ => false

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i w dest : Nat}
    {imm : BitVec 13} {right left : BitVec 5} {test : bop}
    (site : BranchAt i w dest imm right left test)
    (frame : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (lhs rhs : Address)
    (readL : ∀ next, (rX_bits (r left)).run (put t .nextPC next) = .ok lhs (put t .nextPC next))
    (readR : ∀ next, (rX_bits (r right)).run (put t .nextPC next) = .ok rhs (put t .nextPC next)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if branchTest test lhs rhs then address l.actualEntry dest else address l.actualEntry (i+w))) := by
  have member : i ∈ sites := by cases site <;> decide
  have targetMember : dest ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (w, .BTYPE (imm, r right, r left, test)) := by cases site <;> rfl
  apply branchStep h frame member pc enc
  intro staged eq
  subst staged
  let next := address l.actualEntry (i+w)
  let staged := put t .nextPC next
  have hpc := inStage t next .PC _ (by decide) pc
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump staged (address l.actualEntry dest) (alignedSite h dest targetMember)
    (zca_of_frame f'.protectedFrame h.misa)
  have target : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest := by
    cases site
    · change l.actualEntry + 8#64 + 228#64 = l.actualEntry + 236#64
      bv_omega
    · change l.actualEntry + 20#64 + 216#64 = l.actualEntry + 236#64
      bv_omega
    · change l.actualEntry + 32#64 + 192#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 44#64 + 180#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 60#64 + 164#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 68#64 + 156#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 76#64 + 148#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 84#64 + 140#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 100#64 + 124#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 104#64 + 24#64 = l.actualEntry + 128#64
      bv_omega
    · change l.actualEntry + 112#64 + 112#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 120#64 + 104#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 132#64 + 92#64 = l.actualEntry + 224#64
      bv_omega
    · change l.actualEntry + 152#64 + 12#64 = l.actualEntry + 164#64
      bv_omega
    · change l.actualEntry + 172#64 + 20#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 188#64 + (-12#64) = l.actualEntry + 176#64
      bv_omega
    · change l.actualEntry + 212#64 + (-20#64) = l.actualEntry + 192#64
      bv_omega
  have less : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  have greater : zopz0zKzJ_u lhs rhs = decide (rhs.toNat ≤ lhs.toNat) := by
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
  change (execute_BTYPE imm (r right) (r left) test).run staged = _
  have rl := readL next
  have rr := readR next
  change (rX_bits (r left)).run staged = .ok lhs staged at rl
  change (rX_bits (r right)).run staged = .ok rhs staged at rr
  cases site <;>
    simp only [execute_BTYPE, run_bind, run_pure, rl, rr, branchTest, greater, less]
  all_goals
    try simp only [Bool.not_eq_true, Bool.not_eq_false, beq_iff_eq]
    split <;> first
    | rfl
    | simp_all only [run_bind, run_read staged .PC _ hpc, Bool.not_eq_true, Bool.not_eq_false,
        beq_iff_eq, if_pos, if_neg, target, permit] <;> rfl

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
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 124)) :
    Executes [event l.actualEntry 124] t (setPCs t (address l.actualEntry 136)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 128)
  let target := address l.actualEntry 136
  have hpc := inStage t (address l.actualEntry 128) .PC _ (by decide) pc
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 124 + sign_extend (m := 64) (12#21) = target := by
    change l.actualEntry + 124 + (12 : Address) = l.actualEntry + 136
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 124 + sign_extend (m := 64) (12#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 136 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 124) (address l.actualEntry 128) (12#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f'.protectedFrame h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 124) t := run_read _ _ _ pc
  have seen : (observed (.JAL (12, r 0))).run t = .ok (event l.actualEntry 124) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 4) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec


theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : i = 220 ∨ i = 232 ∨ i = 240)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event l.actualEntry i] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry (i+4)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f'.protectedFrame h.misa)
    (landing_disabled_of_frame f'.protectedFrame h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have member : i ∈ sites := by rcases site with rfl | rfl | rfl <;> decide
  have enc : expandedAt i = some (4, .JALR (0, r 1, r 0)) := by rcases site with rfl | rfl | rfl <;> rfl
  have exec := ordinaryStep h f member pc enc seen
    (after := put staged .nextPC (callReturn l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

end Quic.DerIntGet.RISCV64
