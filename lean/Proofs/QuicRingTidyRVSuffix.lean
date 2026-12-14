import Proofs.QuicRingTidyRVObserve
import Proofs.QuicRingTidyRV
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

private theorem fetchCompressed {mapping : LinuxMapping} {s : RAMMachine}
    {pc : Address} {half high : BitVec 16} (g : SuffixFetchGrant mapping s pc half high)
    (compressed : isRVC half = true) : (fetch ()).run s = .ok (.F_RVC half) s := by
  simpa only [compressed, if_true] using
    fetch_from_mapping pc half high g.atPC g.aligned g.compressed (initialFetchGranules_to_fetchGranules g.executable)

private theorem retireStore {mapping : LinuxMapping} {s : RAMMachine}
    {pc metadata off physical value : Address} {reg : regidx} {half high : BitVec 16}
    (g : SuffixStoreGrant mapping s pc metadata off physical value reg half high)
    (encoded : isRVC half = true) (i : instruction)
    (decodes : (encdec_compressed_backwards half).run s = .ok i s)
    (imm : BitVec 12) (immediate : sign_extend (m := 64) imm = off)
    (exec : executeSuffix i = execute_STORE imm reg (r 10) 8) :
    (retireFetched executeSuffix).run s = .ok true (suffixStore s pc physical value) := by
  let stage := prefixStage s pc
  let after := patchWord stage physical value
  have access : (vmem_write (r 10) off 8 value (.Store .Data) false false false).run stage =
      .ok (.Ok true) after := by
    have pointer := g.pointer
    change (rX_bits (.Regidx 10#5)).run (prefixStage s pc) = .ok metadata (prefixStage s pc) at pointer
    have address := g.writable.unmasked
    have write := virtualWordWrite g.writable g.aligned value
    simp only [EStateM.run] at pointer address write
    simp [stage, after, vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, address, write,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have effect : (executeSuffix i).run stage = .ok (.Retire_Success ()) after := by
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run stage = .ok () stage := rfl
    have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = value := by
      change (value.extractLsb' 0 64).setWidth 64 = value
      rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
      simp
    have read := g.source
    change (rX_bits reg).run stage = .ok value stage at read
    rw [exec]
    simp only [execute_STORE, run_bind, run_pure, width, read]
    erw [low, immediate, access]
    rfl
  have next : after.regs.get? .nextPC = some (pc + 2#64) := by
    have patchRegs : ∀ (base address word), (patchWord base address word).regs = base.regs := by
      intro base address word
      unfold patchWord
      generalize List.range 8 = indices
      induction indices generalizing base with
      | nil => rfl
      | cons index rest ih => exact ih _
    rw [show after.regs = stage.regs from patchRegs _ _ _]
    exact read_put _ .nextPC _
  exact retire_compressed executeSuffix half i pc (pc + 2) g.code.atPC
    (fetchCompressed g.code encoded) decodes effect next

private theorem return_to_link (s : RAMMachine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (r 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (r 1)).run s = .ok () s := by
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

private theorem suffix_steps :
  ∀ (mapping : LinuxMapping) (s : RAMMachine)
    (pc metadata head count headPhysical countPhysical target : Address),
    let s0 := suffixStore s pc headPhysical head
    let s1 := suffixStore s0 (pc + 2) countPhysical count
    let s2 := suffixStatus s1 (pc + 2 + 2)
    SuffixStoreGrant mapping s pc metadata 8 headPhysical head (r 13) 0xe514 0xe918 →
    SuffixStoreGrant mapping s0 (pc + 2) metadata 16 countPhysical count (r 14) 0xe918 0x4501 →
    SuffixFetchGrant mapping s1 (pc + 2 + 2) 0x4501 0x8082 →
    SuffixReturnGrant mapping s2 (pc + 2 + 2 + 2) target →
    (retireFetched executeSuffix).run s = .ok true s0 ∧
    (retireFetched executeSuffix).run s0 = .ok true s1 ∧
    (retireFetched executeSuffix).run s1 = .ok true s2 ∧
    (retireFetched executeSuffix).run s2 = .ok true (suffixReturn s2 (pc + 2 + 2 + 2) target) := by
  intro mapping s pc metadata head count headPhysical countPhysical target s0 s1 s2 g0 g1 g2 g3
  let pc1 := pc + 2#64
  let pc2 := pc1 + 2#64
  let pc3 := pc2 + 2#64
  have step0 : (retireFetched executeSuffix).run s = .ok true s0 :=
    retireStore g0 (by decide) _ (decode15 s g0.code.compressed) 8 rfl rfl
  have step1 : (retireFetched executeSuffix).run s0 = .ok true s1 :=
    retireStore g1 (by decide) _ (decode16 s0 g1.code.compressed) 16 rfl rfl
  have effect2 : (executeSuffix (.C_LI (0, r 10))).run (prefixStage s1 pc2) =
      .ok (.Retire_Success ()) (put (prefixStage s1 pc2) .x10 0) := rfl
  have next2 : (put (prefixStage s1 pc2) .x10 0).regs.get? .nextPC = some (pc2 + 2) :=
    (read_put_other _ .x10 .nextPC _ (by decide)).trans (read_put _ .nextPC _)
  have step2 : (retireFetched executeSuffix).run s1 = .ok true s2 :=
    retire_compressed executeSuffix 0x4501 _ pc2 (pc2 + 2) g2.atPC
      (fetchCompressed g2 (by decide)) (decode17 s1 g2.compressed) effect2 next2
  have atLink : (prefixStage s2 pc3).regs.get? .x1 = some target :=
    (read_put_other s2 .nextPC .x1 _ (by decide)).trans g3.link
  have effect3 : (executeSuffix (.C_JR (r 1))).run (prefixStage s2 pc3) =
      .ok (.Retire_Success ()) (put (prefixStage s2 pc3) .nextPC target) :=
    return_to_link _ _ _ atLink (read_put _ .nextPC _) g3.targetAligned g3.compressed g3.noLanding
  have step3 : (retireFetched executeSuffix).run s2 = .ok true (suffixReturn s2 pc3 target) :=
    retire_compressed executeSuffix 0x8082 _ pc3 target g3.code.atPC
      (fetchCompressed g3.code (by decide)) (decode18 s2 g3.code.compressed) effect3
      (read_put _ .nextPC _)
  exact ⟨step0, step1, step2, step3⟩

theorem suffix_execution : SuffixExecutionExpected := by
  intro mapping s pc metadata head count headPhysical countPhysical target s0 s1 s2 g0 g1 g2 g3
  obtain ⟨step0, step1, step2, step3⟩ :=
    suffix_steps mapping s pc metadata head count headPhysical countPhysical target g0 g1 g2 g3
  simp only [storesAndReturn, run_bind, step0, step1, step2, step3, Bool.not_true,
    Bool.false_eq_true, if_false]
  rfl

theorem suffix_trace (c : Call) (s : RAMMachine) :
    SuffixStoreGrant c.mapping s c.exit c.metadata 8 c.headPhysical c.finalHead (r 13) 0xe514 0xe918 →
    SuffixStoreGrant c.mapping (c.headStored s) (c.exit + 2) c.metadata 16
      c.countPhysical c.finalCount (r 14) 0xe918 0x4501 →
    SuffixFetchGrant c.mapping (c.countStored s) (c.exit + 2 + 2) 0x4501 0x8082 →
    SuffixReturnGrant c.mapping (c.statusSet s) (c.exit + 2 + 2 + 2) c.target →
    Fetched c.base executeSuffix (suffixEvents c) s (c.finished s) := by
  intro g0 g1 g2 g3
  obtain ⟨step0, step1, step2, step3⟩ := suffix_steps c.mapping s c.exit c.metadata
    c.finalHead c.finalCount c.headPhysical c.countPhysical c.target g0 g1 g2 g3
  have o0 : observe c.base s = some (event c.base 34 none (some (c.metadata + 8, 8))) := by
    rw [observe_at (i := 34) (base := c.base) g0.code.atPC (by decide)]
    exact congrArg (fun v => some (event c.base 34 none v)) (observe_register g0.pointer)
  have pc1 : c.exit + 2 = scanPC c.base 36 := by
    rw [Call.exit, scanPC, scanPC, BitVec.add_assoc]
    rfl
  have pc2 : c.exit + 2 + 2 = scanPC c.base 38 := by
    rw [pc1, scanPC, scanPC, BitVec.add_assoc]
    rfl
  have pc3 : c.exit + 2 + 2 + 2 = scanPC c.base 40 := by
    rw [pc2, scanPC, scanPC, BitVec.add_assoc]
    rfl
  have o1 : observe c.base (c.headStored s) = some (event c.base 36 none (some (c.metadata + 16, 8))) := by
    have ip := g1.code.atPC
    rw [pc1] at ip
    rw [observe_at ip (by decide)]
    have pointer := g1.pointer
    rw [pc1] at pointer
    exact congrArg (fun v => some (event c.base 36 none v)) (observe_register pointer)
  have o2 : observe c.base (c.countStored s) = some (event c.base 38 none none) := by
    have ip := g2.atPC
    rw [pc2] at ip
    exact observe_at ip (by decide)
  have o3 : observe c.base (c.statusSet s) = some (event c.base 40 none none) := by
    have ip := g3.code.atPC
    rw [pc3] at ip
    exact observe_at ip (by decide)
  exact .next o0 step0 (.next o1 step1 (.next o2 step2 (.next o3 step3 (.done _))))

end Quic.RingTidy.RISCV64
