import Expected.QuicHpMaskRISCV64Sequence
import Proofs.QuicHpMaskRISCV64Memory

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem scalar_ready {s t : RAMMachine} {scalar : instruction}
    (ready : ScalarReady s scalar t) :
    (executeScalar scalar).run s = .ok (.Retire_Success ()) t := by
  cases ready with
  | addi imm src dst word t read write =>
    simp only [executeScalar, execute_ITYPE, run_bind, run_pure, read, write, RETIRE_SUCCESS]
  | add src1 src2 dst first second t read1 read2 write =>
    simp only [executeScalar, execute_RTYPE, run_bind, run_pure, read1, read2, write, RETIRE_SUCCESS]
  | load imm src dst word t read write =>
    exact load_effect _ src dst imm word t read write
  | store imm src dst word physical read write =>
    exact store_effect _ src dst imm word _ read write

private theorem sequence {base : Address} {program : List Site} {s t : RAMMachine}
    (included : ∀ site ∈ program, site ∈ sites)
    (ready : SequenceReady base program s t) : Replay base s program.length t := by
  induction ready with
  | nil => exact Replay.done _
  | cons live expanded effects atNext tail ih =>
    rename_i site rest _ _ _ _
    have head := one_fallthrough (included site (List.mem_cons_self)) live
      (by simpa only [execute, expanded] using scalar_ready effects) atNext
    have restDone := ih (fun k hk => included k (List.mem_cons_of_mem _ hk))
    simpa [Nat.add_comm] using head.append restDone

theorem prefix_and_restore : prefixAndRestoreExpected := by
  intro base s t
  refine ⟨?_, ?_⟩
  · intro ready
    exact sequence (fun k hk => List.mem_of_mem_take hk) ready
  · intro ready
    exact sequence (fun k hk => List.mem_of_mem_drop (List.mem_of_mem_take hk)) ready

theorem stack_pop : PopExpected := by
  intro base s sp live atSP
  let pre := staged base stackPop s
  have reg : pre.regs.get? .x2 = some sp := (read_put_other _ _ _ _ (by decide)).trans atSP
  have rd : (rX_bits (.Regidx 2#5)).run pre = .ok sp pre := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre .x2 sp reg]
  refine one_fallthrough (site := stackPop)
    (List.getElem_mem (l := sites) (n := 51) (by decide)) live ?_ ?_
  · change (execute_ITYPE 208 (.Regidx 2) (.Regidx 2) .ADDI).run pre = _
    exact scalar_ready (ScalarReady.addi 208 (.Regidx 2) (.Regidx 2) sp _ rd rfl)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

private theorem return_to_link (s : RAMMachine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1#5) (.Regidx 0#5)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1#5)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1#5)).run s = .ok () s := by
    simp [update_elp_state, noLandingPad]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

theorem wrapper_return : ReturnExpected := by
  intro base s target live atRa noLandingPad aligned
  let pre := staged base returnSite s
  have member : returnSite ∈ sites := List.getElem_mem (l := sites) (n := 52) (by decide)
  obtain ⟨atPC, misa, landingPads, fetched⟩ := live
  have dc := decoded s (zca_enabled s misa) landingPads returnSite member
  have atLink : pre.regs.get? .x1 = some target := (read_put_other _ _ _ _ (by decide)).trans atRa
  have ret := return_to_link pre target (fallthrough base returnSite) atLink
    (read_put _ _ _) aligned (zca_after_nextPC s (fallthrough base returnSite) misa) noLandingPad
  have result : (execute returnSite.instr).run pre =
      .ok (.Retire_Success ()) (put pre .nextPC target) := ret
  have retired : (retireDecoded execute returnSite.encoding.width returnSite.instr).run s =
      .ok true (returnState base s target) := by
    have getPC : (get_arch_pc ()).run s = .ok (base + 118#64) s := run_read _ _ _ atPC
    have inc : base + 118#64 + BitVec.ofNat 64 returnSite.encoding.width =
        fallthrough base returnSite := by
      simp [fallthrough, returnSite, Encoding.width, BitVec.add_assoc]
    have nextPC := read_put pre .nextPC target
    simp only [retireDecoded, run_bind, getPC, inc, run_next_pc,
      ← show pre = put s .nextPC (fallthrough base returnSite) from rfl,
      result, run_tick _ _ nextPC, run_pure, returnState]
    rfl
  exact Replay.step member atPC fetched dc retired (Replay.done _)

end Quic.HpMask.RISCV64
