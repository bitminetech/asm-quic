import Expected.QuicMayElicitRVSuffix
import Proofs.QuicMayElicitRVMiddle
import Proofs.QuicMayElicitRVPrefix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {m : Resume} {phys : Address} {s t : RAMMachine} {n off : Nat}

private theorem regFrame (h : ExitFrame m phys s) (r : Register) (v : RegisterType r)
    (ok : r ∈ Register.x1 :: Register.x2 :: scratch) : ExitFrame m phys (put s r v) := by
  refine ⟨?_, h.2⟩
  intro q hq
  have ne : q ≠ r := fun eq => hq (eq.symm ▸ ok)
  exact (read_put_other _ _ _ _ ne).trans (h.1 q hq)

private theorem widen (h : Preserved m s) : ExitFrame m phys s := by
  refine ⟨fun r hr => h.1 r (fun bad => hr (by simp [bad])), ?_⟩
  intro i _
  rw [h.2]

private theorem config (e : SuffixEntry m phys) (h : ExitFrame m phys s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have isa := (h.1 .misa (by decide)).trans e.isa
  have user := (h.1 .cur_privilege (by decide)).trans e.user
  have sup := (h.1 .senvcfg (by decide)).trans e.supervisor
  have mach := (h.1 .menvcfg (by decide)).trans e.machine
  exact ⟨zca_enabled s isa, landing_pads_disabled s user (user_landing_disabled s isa sup mach)⟩

private theorem short (e : SuffixEntry m phys) (h : ExitFrame m phys s)
    (run : (suffixSteps n).run m.start = .ok true s) (pc : s.regs.get? .PC = some (atOffset off))
    (here : off ∈ [128, 130, 132, 134]) (enc : Encoding) (inst : instruction)
    (inside : (⟨off, enc, inst⟩ : Site) ∈ sites)
    (target : Address)
    (effect : (executeSuffix inst).run (put s .nextPC (atOffset off + 2#64)) =
      .ok (.Retire_Success ()) t) (next : t.regs.get? .nextPC = some target) :
    (suffixSteps (n + 1)).run m.start = .ok true (put t .PC target) := by
  have pairs : Sail.BitVec.access (atOffset off) 0 = 0#1 ∧ isRVC (halfword off) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨zca, pads⟩ := config e h
  have ft := fetch_from_mapping _ _ _ pc pairs.1 zca
    (initialFetchGranules_to_fetchGranules (e.image s h off (List.mem_cons_of_mem _ here)))
  have dec := decode_equal s _ inside zca pads
  change (decode off).run s = .ok inst s at dec
  rw [decode, if_pos pairs.2] at dec
  rw [if_pos pairs.2] at ft
  rw [suffixSteps, run_bind, run]
  exact retire_compressed _ _ _ _ _ pc ft dec effect next

private def value (m : Resume) := (decisionWord (resumeInput m)).toBitVec

private theorem store (e : SuffixEntry m phys) (cut : RingCutpoint (resumeInput m) (spill m 40)) :
    ∃ t, (suffixSteps 30).run m.start = .ok true t ∧ ExitFrame m phys t ∧
      t.regs.get? .PC = some (atOffset 128) ∧ t.regs.get? .x2 = some m.sp ∧
      t.mem = (patchWord m.start phys (value m)).mem := by
  obtain ⟨u, run, h, pc, out, data⟩ := fetched_middle m e.toMiddleEntry
  have sp := (h.1 .x2 (by decide)).trans e.sp
  let stage := put u .nextPC (atOffset 128)
  let after := patchWord stage phys (value m)
  have frame : Preserved m stage := by
    refine ⟨?_, h.2⟩
    intro r hr
    have ne : r ≠ .nextPC := by intro eq; subst r; exact hr (by decide)
    exact (read_put_other _ _ _ _ ne).trans (h.1 r hr)
  have ptr : (rX_bits (.Regidx 14)).run stage = .ok (spill m 32) stage := by
    have reg : stage.regs.get? .x14 = some (spill m 32) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans out
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x14 _ reg
  have src : (rX_bits (.Regidx 5)).run stage = .ok (value m) stage := by
    have reg : stage.regs.get? .x5 = some (value m) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans (data cut)
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x5 _ reg
  have eff : (execute_STORE 0 (.Regidx 5) (.Regidx 14) 8).run stage =
      .ok (.Retire_Success ()) after := by
    exact run_store_word _ _ (e.write _ frame) e.outputAligned _ ptr
      (by change spill m 32 + 0#64 = spill m 32; simp) src
  obtain ⟨zca, pads⟩ := config e (widen h)
  have ft := fetch_from_mapping _ _ _ pc (by decide +kernel) zca
    (initialFetchGranules_to_fetchGranules (e.image u (widen h) 124 (by decide)))
  rw [if_neg (by decide +kernel : ¬ isRVC (halfword 124) = true)] at ft
  have dec := decode_equal u sites[38] (List.getElem_mem (by decide)) zca pads
  change (decode 124).run u = .ok (.STORE (0, .Regidx 5, .Regidx 14, 8)) u at dec
  rw [decode, if_neg (by decide +kernel : ¬ isRVC (halfword 124) = true)] at dec
  have regs : after.regs = stage.regs := wordRegs _ _ _
  have protectedStore : ExitFrame m phys after := by
    refine ⟨?_, ?_⟩
    · rw [regs]; exact (widen (phys := phys) frame).1
    · intro i separate
      exact (patchWord_outside stage phys (value m) i separate).trans ((widen frame).2 i separate)
  refine ⟨put after .PC (atOffset 128), ?_, regFrame protectedStore _ _ (by decide),
    read_put _ _ _, ?_, wordMem (s := stage) (t := m.start) _ _ frame.2⟩
  · rw [suffixSteps, run_bind, run]
    have npc : after.regs.get? .nextPC = some (atOffset 128) := by rw [regs]; exact read_put _ _ _
    exact retire_base executeSuffix _ _ _ _ pc ft dec eff npc
  · rw [read_put_other _ .PC .x2 _ (by decide), regs]
    exact (read_put_other _ .nextPC .x2 _ (by decide)).trans sp

open Resources Contract

private theorem restore (e : SuffixEntry m phys) (cut : RingCutpoint (resumeInput m) (spill m 40)) :
    sample suffixSteps m.start 31 sites[40] =
      some [⟨.fetch, atOffset 130, 2⟩, ⟨.read, m.sp + 48, 8⟩] ∧
    ∃ t, (suffixSteps 32).run m.start = .ok true t ∧ ExitFrame m phys t ∧
      t.regs.get? .PC = some (atOffset 132) ∧ t.regs.get? .x2 = some m.sp ∧
      t.regs.get? .x1 = some (spill m 48) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord m.start phys (value m)).mem := by
  obtain ⟨s, run, h, pc, sp, mem⟩ := store e cut
  let stage := put s .nextPC (atOffset 130)
  let zeroed := put stage .x10 0
  let u := put zeroed .PC (atOffset 130)
  have clear : (executeSuffix (.C_LI (0, .Regidx 10))).run stage =
      .ok (.Retire_Success ()) zeroed := by
    change (execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI).run stage = _
    exact add_immediate _ _ _ 0 rfl rfl
  have npc : zeroed.regs.get? .nextPC = some (atOffset 130) :=
    (read_put_other _ .x10 .nextPC _ (by decide)).trans (read_put _ _ _)
  have cleared : (suffixSteps 31).run m.start = .ok true u :=
    short e h run pc (by decide) (.compressed 0x4501) (.C_LI (0, .Regidx 10))
      (List.getElem_mem (l := sites) (n := 39) (by decide)) _ clear npc
  have hu : ExitFrame m phys u :=
    regFrame (regFrame (regFrame h _ _ (by decide)) _ _ (by decide)) _ _ (by decide)
  let staged := put u .nextPC (atOffset 132)
  let loaded := put staged .x1 (spill m 48)
  have frame : ExitFrame m phys staged := regFrame hu _ _ (by decide)
  have stack : staged.regs.get? .x2 = some m.sp := by
    simp (disch := decide) only [staged, u, zeroed, stage, read_put_other, sp]
  have grant := e.restore staged frame
  obtain ⟨bits, status, mp⟩ := grant.mstatus
  obtain ⟨mode, translation⟩ := grant.mode
  have user := (frame.1 .cur_privilege (by decide)).trans e.user
  have read : (vmem_read (.Regidx 2) 48 8 (.Load .Data) false false false).run staged =
      .ok (.Ok (spill m 48)) staged :=
    registerWordRead _ (readStack _ _ stack) grant.unmasked bits mode status mp user translation
      grant.access e.savedAligned
  have eff : (executeSuffix (.C_LDSP (6, .Regidx 1))).run staged =
      .ok (.Retire_Success ()) loaded := by
    change (execute_LOAD 48 (.Regidx 2) (.Regidx 1) false 8).run staged = _
    have assertion : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, assertion]
    erw [read]
    change (wX_bits _ (extend_value false (spill m 48)) >>= fun _ => pure RETIRE_SUCCESS).run staged = _
    rw [show extend_value (k_n := 64) false (spill m 48) = spill m 48 by
      simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
    rfl
  have next : loaded.regs.get? .nextPC = some (atOffset 132) :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  have ip : u.regs.get? .PC = some (atOffset 130) := read_put _ _ _
  have done := short e hu cleared ip (by decide) (.compressed 0x70c2) (.C_LDSP (6, .Regidx 1))
    (List.getElem_mem (l := sites) (n := 40) (by decide)) _ eff next
  constructor
  · have reg : u.regs.get? .x2 = some m.sp := by
      simp (disch := decide) only [u, zeroed, stage, read_put_other, sp]
    exact sample_at (run := suffixSteps) (n := 31) cleared ip sites[40]
      (data := [⟨.read, m.sp + 48, 8⟩]) (by
        change (u.regs.get? .x2).map _ = _
        rw [reg]
        rfl)
  refine ⟨_, done, regFrame (regFrame frame _ _ (by decide)) _ _ (by decide),
    read_put _ _ _, ?_, ?_, ?_, mem⟩
  all_goals simp (disch := decide) only [loaded, staged, u, zeroed, stage, read_put_other, read_put, sp]

private theorem final_steps (e : SuffixEntry m phys) (cut : RingCutpoint (resumeInput m) (spill m 40)) :
    suffixObs m.start = expectedBlock (resumeKey m) rvSuffix ∧
    ∃ t, (suffixSteps 34).run m.start = .ok true t ∧ ExitFrame m phys t ∧
      t.regs.get? .PC = some (spill m 48) ∧ t.regs.get? .x1 = some (spill m 48) ∧
      t.regs.get? .x2 = some (m.sp + 64) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord m.start phys (decisionWord (resumeInput m)).toBitVec).mem := by
  obtain ⟨v31, s, run, h, pc, sp, lr, status, mem⟩ := restore e cut
  let stage := put s .nextPC (atOffset 134)
  let popped := put stage .x2 (m.sp + 64)
  let u := put popped .PC (atOffset 134)
  have stack : stage.regs.get? .x2 = some m.sp :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans sp
  have pop : (executeSuffix (.C_ADDI16SP 4)).run stage =
      .ok (.Retire_Success ()) popped := by
    change (execute_ITYPE 64 (.Regidx 2) (.Regidx 2) .ADDI).run stage = _
    exact add_immediate _ _ _ _ (readStack _ _ stack) rfl
  have next : popped.regs.get? .nextPC = some (atOffset 134) :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  have released : (suffixSteps 33).run m.start = .ok true u :=
    short e h run pc (by decide) (.compressed 0x6121) (.C_ADDI16SP 4)
      (List.getElem_mem (l := sites) (n := 41) (by decide)) _ pop next
  have hu : ExitFrame m phys u :=
    regFrame (regFrame (regFrame h _ _ (by decide)) _ _ (by decide)) _ _ (by decide)
  let staged := put u .nextPC (atOffset 136)
  have frame : ExitFrame m phys staged := regFrame hu _ _ (by decide)
  have link : staged.regs.get? .x1 = some (spill m 48) := by
    simp (disch := decide) only [staged, u, popped, stage, read_put_other, lr]
  obtain ⟨zca, pads⟩ := config e frame
  have eff : (executeSuffix (.C_JR (.Regidx 1))).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC (spill m 48)) :=
    run_link_return staged _ (atOffset 136) link (read_put _ _ _) e.targetAligned zca pads
  have ip : u.regs.get? .PC = some (atOffset 134) := read_put _ _ _
  have done := short e hu released ip (by decide) (.compressed 0x8082) (.C_JR (.Regidx 1))
    (List.getElem_mem (l := sites) (n := 42) (by decide)) _ eff (read_put _ _ _)
  constructor
  · obtain ⟨w, mid, _, pm, out, _⟩ := fetched_middle m e.toMiddleEntry
    have v29 := sample_at (run := suffixSteps) (n := 29) mid pm sites[38]
      (data := [⟨.write, spill m 32 + 0, 8⟩]) (by
        change (w.regs.get? .x14).map _ = _
        rw [out]
        rfl)
    obtain ⟨z, st, _, pz, _⟩ := store e cut
    have v30 := sample_at (run := suffixSteps) (n := 30) st pz sites[39] (data := []) rfl
    have v32 := sample_at (run := suffixSteps) (n := 32) run pc sites[41] (data := []) rfl
    have v33 := sample_at (run := suffixSteps) (n := 33) released ip sites[42] (data := []) rfl
    have tail : (suffixObs m.start).drop 29 = expectedBlock (resumeKey m) (rvSuffix.drop 29) :=
      cons_eq v29 <| cons_eq v30 <| cons_eq v31 <| cons_eq v32 <| cons_eq v33 rfl
    rw [← List.take_append_drop 29 (suffixObs m.start), middle_trace e.toMiddleEntry, tail,
      expectedBlock, expectedBlock, ← List.map_append, List.take_append_drop]
    rfl
  refine ⟨_, done, regFrame (regFrame frame _ _ (by decide)) _ _ (by decide),
    read_put _ _ _, ?_, ?_, ?_, mem⟩
  all_goals simp (disch := decide) only [staged, u, popped, stage, read_put_other, read_put, lr, status]

theorem fetched_suffix : SuffixExpected := fun _ _ e cut => (final_steps e cut).2

theorem suffix_trace (e : SuffixEntry m phys) (cut : RingCutpoint (resumeInput m) (spill m 40)) :
    suffixObs m.start = expectedBlock (resumeKey m) rvSuffix := (final_steps e cut).1

end Quic.MayElicit.RVImage
