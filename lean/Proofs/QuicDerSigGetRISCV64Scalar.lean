import Proofs.QuicDerSigGetRISCV64Nested

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address callReturn)
open Quic.DerIntGet.RISCV64 (r reg scalar observed advance setPCs inStage
  Assignment GPR Resolved branchTest fetchDecode stepFinish)

abbrev event (base : Address) (offset : Nat) : Access := ⟨address base offset, none, none⟩
abbrev readAt (base : Address) (offset : Nat) (a : Address) (n : Nat) : Access :=
  ⟨address base offset, some (a,n), none⟩
abbrev writeAt (base : Address) (offset : Nat) (a : Address) (n : Nat) : Access :=
  ⟨address base offset, none, some (a,n)⟩

theorem unobserved {s : RAMMachine} {b : Address} {i : Nat} {ins : instruction}
    (pc : s.regs.get? .PC = some (address b i))
    (plain : match ins with | .LOAD _ | .STORE _ => False | _ => True) :
    (observed ins).run s = .ok (event b i) s := by
  have archPC : (get_arch_pc ()).run s = .ok (address b i) s := run_read _ .PC _ pc
  cases ins <;> first | exact plain.elim | simp only [observed, run_bind, run_pure, archPC, event]

theorem stepAdd {l s t i width imm src dst} {q : Register} (h : Loaded l s)
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (encoding : expandedAt i = some (width, .ITYPE (imm, r src, r dst, .ADDI)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address) (dstTy : RegisterType q = Address) (notPC : q ≠ .nextPC)
    (get : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok value (put t .nextPC next))
    (set : ∀ m v, (wX_bits (r dst) v).run m = .ok () (put m q (dstTy.symm ▸ v))) :
    Executes [event l.actualEntry i] t
      (advance t q (dstTy.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+width))) := by
  refine .next pc ?_ (.stop _)
  unfold advance
  refine ordinaryStep h f site pc encoding (unobserved pc trivial) ?_ ?_
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, get, set]
    rfl
  · exact (read_put_other _ _ _ _ (Ne.symm notPC)).trans (read_put _ _ _)

theorem overwriteNext (s : RAMMachine) (old a : Address) :
    put (put s .nextPC old) .nextPC a = put s .nextPC a := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : CallFrame s t)
    (inside : i ∈ offsetsRISCV64) (pc : t.regs.get? .PC = some (address l.actualEntry i))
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
    simp only [observed, run_bind, readPC, run_pure, event]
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

inductive BranchAt : Nat → Nat → BitVec 13 → BitVec 5 → BitVec 5 → bop → Prop
  | found : BranchAt 16 184 168 6 5 .BLTU
  | signature : BranchAt 28 184 156 6 5 .BLTU
  | small : BranchAt 52 192 140 6 5 .BLTU
  | large : BranchAt 60 192 132 5 6 .BLTU
  | tag : BranchAt 72 192 120 7 6 .BNE
  | length : BranchAt 84 192 108 7 6 .BNE
  | next : BranchAt 132 192 60 0 5 .BEQ
  | endOffset : BranchAt 172 192 20 6 5 .BNE

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i dest : Nat}
    {imm : BitVec 13} {right left : BitVec 5} {test : bop}
    (site : BranchAt i dest imm right left test)
    (frame : CallFrame s t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (lhs rhs : Address)
    (readL : ∀ next, (rX_bits (r left)).run (put t .nextPC next) = .ok lhs (put t .nextPC next))
    (readR : ∀ next, (rX_bits (r right)).run (put t .nextPC next) = .ok rhs (put t .nextPC next)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if branchTest test lhs rhs then address l.actualEntry dest else address l.actualEntry (i+4))) := by
  have member : i ∈ offsetsRISCV64 := by cases site <;> decide
  have targetMember : dest ∈ offsetsRISCV64 := by cases site <;> decide
  have enc : expandedAt i = some (4, .BTYPE (imm, r right, r left, test)) := by cases site <;> rfl
  apply branchStep h frame member pc enc
  intro staged eq
  subst staged
  let next := address l.actualEntry (i+4)
  let staged := put t .nextPC next
  have hpc := inStage t next .PC _ (by decide) pc
  have misa := trackedReg frame (q := .misa) (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have permit := permit_jump staged (address l.actualEntry dest) (alignedSite h dest targetMember)
    (zca_after_nextPC t next misa)
  have target : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest := by
    cases site
    · change l.actualEntry + 16#64 + 168#64 = l.actualEntry + 184#64
      bv_omega
    · change l.actualEntry + 28#64 + 156#64 = l.actualEntry + 184#64
      bv_omega
    · change l.actualEntry + 52#64 + 140#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 60#64 + 132#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 72#64 + 120#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 84#64 + 108#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 132#64 + 60#64 = l.actualEntry + 192#64
      bv_omega
    · change l.actualEntry + 172#64 + 20#64 = l.actualEntry + 192#64
      bv_omega
  have less : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  change (execute_BTYPE imm (r right) (r left) test).run staged = _
  have rl := readL next
  have rr := readR next
  change (rX_bits (r left)).run staged = .ok lhs staged at rl
  change (rX_bits (r right)).run staged = .ok rhs staged at rr
  cases site <;>
    simp only [execute_BTYPE, run_bind, run_pure, rl, rr, branchTest, less]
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

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine} {i dest : Nat} {imm : BitVec 21}
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64) (targetSite : dest ∈ offsetsRISCV64)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (4, .JAL (imm, r 0)))
    (targetEq : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest) :
    Executes [event l.actualEntry i] t (setPCs t (address l.actualEntry dest)) := by
  let next := address l.actualEntry (i+4)
  let staged := put t .nextPC next
  let target := address l.actualEntry dest
  have atPC := inStage t next .PC _ (by decide) pc
  have mi := trackedReg f (q := .misa) (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h dest targetSite
  have effect := jumpEffect staged (address l.actualEntry i) next imm
    atPC (read_put _ _ _) aligned (zca_after_nextPC t next mi)
  rw [targetEq] at effect
  have retired := ordinaryStep h f site pc encoding (unobserved pc trivial)
    (after := put staged .nextPC target) effect (read_put _ _ _)
  exact .next pc (by simpa only [staged, next, target, setPCs, overwriteNext] using retired) (.stop _)

theorem stepReturn {l s t} (h : Loaded l s) (f : CallFrame s t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 216))
    (link : t.regs.get? .x1 = some (callReturn l)) :
    Executes [event l.actualEntry 216] t (setPCs t (callReturn l)) := by
  let next := address l.actualEntry 220
  let staged := put t .nextPC next
  have mi := trackedReg f (q := .misa) (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have su := trackedReg f (q := .senvcfg) (by simp [ScratchRegister]) (by decide) (by decide) h.supervisor
  have ma := trackedReg f (q := .menvcfg) (by simp [ScratchRegister]) (by decide) (by decide) h.machineConfig
  have pr := trackedReg f (q := .cur_privilege) (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  have e := run_link_return staged (callReturn l) next (inStage _ _ _ _ (by decide) link)
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_after_nextPC _ _ mi)
    (landing_pads_after_nextPC _ _ mi su ma pr)
  have exec := ordinaryStep h f (by decide : 216 ∈ offsetsRISCV64) pc (width := 4) rfl
    (unobserved pc trivial) (after := put staged .nextPC (callReturn l)) e (read_put _ _ _)
  exact .next pc (by simpa only [staged, next, setPCs, overwriteNext] using exec) (.stop _)

end Quic.DerSigGet.RISCV64
