import Expected.QuicDerNextRISCV64Aligned
import Proofs.QuicDerNextRISCV64
import Proofs.QuicDerNextAligned

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

noncomputable section
namespace Quic.DerNext.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private abbrev loadOffset : instruction := .LOAD (8, r 11, r 5, false, 8)
private abbrev applyOffset : instruction := .RTYPE (r 5, r 10, r 10, .ADD)

private theorem decodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem prefixFetched {l s live} (h : AlignedLoaded l s)
    (f : ProtectedFrame s.footprint s.machine live) (i : Nat) (site : i = 0 ∨ i = 4)
    (pc : live.regs.get? .PC = some (address l.actualEntry i)) :
    fetchDecode.run live = .ok (some (4, if i = 0 then loadOffset else applyOffset)) live := by
  have hi : i ∈ [0,4] := by simpa using site
  have pmod : (address l.actualEntry i).toNat % 2 = 0 := by
    have entry := h.aligned
    rcases site with rfl | rfl <;>
      simp [address, BitVec.toNat_add] <;> omega
  have compressed := zca_of_frame f h.misa
  have start := h.fetch i hi
  have grant := fetchGranules_of_frame h.stableRead f (address l.actualEntry i)
    (prefixHalfword i) (prefixHalfword (i+2))
    (Or.inl ⟨rfl, Or.inl ⟨i, hi, rfl, Or.inr rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inl ⟨i, hi, rfl, Or.inl rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩)
    ⟨start.word, start.low, start.upper⟩
  have got := fetch_from_mapping (address l.actualEntry i) (prefixHalfword i)
    (prefixHalfword (i+2)) pc (halfword_aligned_of_toNat _ pmod) compressed grant
  have landing := landing_disabled_of_frame f h.misa h.supervisor h.machineConfig h.user
  have pause : (currentlyEnabled .Ext_Zihintpause).run live = .ok true live := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  have base0 : isRVC (prefixHalfword 0) = false := by decide
  have base4 : isRVC (prefixHalfword 4) = false := by decide
  unfold fetchDecode
  rw [run_bind, got]
  rcases site with rfl | rfl
  all_goals
    simp only [base0, base4, Bool.false_eq_true, if_false, run_bind, run_pure]
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg, pause, landing, ↓reduceIte]
    rfl

private theorem midFrame (l : Load .linuxRV) (s : Guest) :
    ProtectedFrame s.footprint s.machine (midway l s) :=
  frameAdvance _ _ _ _ _ (by simp [ScratchRegister])

private theorem prefixFrame (l : Load .linuxRV) (s : Guest) :
    ProtectedFrame s.footprint s.machine (afterPrefix l s).machine :=
  frame_trans (midFrame l s) (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem firstStep {l s} (h : AlignedLoaded l s) :
    fetchedStep.run s.machine =
      .ok (some (readAt l.actualEntry 0 (address s.countPointer 8) 8)) (midway l s) := by
  let next := address l.actualEntry 4
  let stage := put s.machine .nextPC next
  have pc : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [address] using h.pc
  have decoded := prefixFetched h (frame_refl s.footprint s.machine) 0 (Or.inl rfl) pc
  change fetchDecode.run s.machine = .ok (some (4, loadOffset)) s.machine at decoded
  have frame : ProtectedFrame s.footprint s.machine stage :=
    frame_put _ _ _ _ (by simp [ScratchRegister])
  obtain ⟨status, ms, mp⟩ := h.mstatus
  obtain ⟨mode, modeAt⟩ := h.translationMode
  have stagedMS : stage.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans ms
  have stagedUser : stage.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.user
  have translation := h.stableRead.userMode s.machine stage mode frame.1 modeAt
  have ram := h.stableRead.transport s.machine stage (address s.countPointer 8) 8 (.Load .Data)
    frame.1 frame.2 (Or.inr ⟨rfl, rfl, rfl⟩) h.offsetRead.granted
  have unmasked := h.stableRead.transformLoad s.machine stage (address s.countPointer 8)
    frame.1 h.offsetRead.unmasked
  have src : (rX_bits (r 11)).run stage = .ok s.countPointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read stage .x11 _ (inStage s.machine _ _ _ (by decide) h.atExtent)]
  have descriptorAlign : (address s.countPointer 8).toNat % 8 = 0 := by
    obtain ⟨_, geometry, _⟩ := h.geometry
    have aligned := geometry.descriptorAligned
    change s.countPointer.toNat % 8 = 0 at aligned
    simp [address, BitVec.toNat_add]
    omega
  have reading := registerWordRead (r 11) (off := 8) src
    (by exact unmasked) status mode stagedMS mp stagedUser translation (by exact ram)
    (by exact descriptorAlign)
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
  have signed (value : Address) : extend_value false value = value := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  have effect : (scalar loadOffset).run stage = .ok (.Retire_Success ()) (put stage .x5 (offsetWord s)) := by
    change (execute_LOAD 8 (r 11) (r 5) false 8).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [reading]
    change (wX_bits (r 5) (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [signed]
    rfl
  have actualPC : (get_arch_pc ()).run s.machine = .ok (address l.actualEntry 0) s.machine :=
    run_read _ _ _ pc
  have actualSrc : (rX_bits (r 11)).run s.machine = .ok s.countPointer s.machine := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h.atExtent]
  have seen : (observed loadOffset).run s.machine =
      .ok (readAt l.actualEntry 0 (address s.countPointer 8) 8) s.machine := by
    simp only [observed, run_bind, actualPC, actualSrc, run_pure]
    rfl
  have ready : (put stage .x5 (offsetWord s)).regs.get? .nextPC = some next :=
    (read_put_other _ .x5 .nextPC _ (by decide)).trans (read_put _ _ _)
  apply stepFinish pc decoded seen _ ready
  change (scalar loadOffset).run (put s.machine .nextPC (address (address l.actualEntry 0) 4)) = _
  rw [addressAdd]
  exact effect

private theorem secondStep {l s} (h : AlignedLoaded l s) :
    fetchedStep.run (midway l s) = .ok (some (event l.actualEntry 4)) (afterPrefix l s).machine := by
  let t := midway l s
  let next := address l.actualEntry 8
  let stage := put t .nextPC next
  have pc : t.regs.get? .PC = some (address l.actualEntry 4) := read_put _ _ _
  have decoded := prefixFetched h (midFrame l s) 4 (Or.inr rfl) pc
  change fetchDecode.run t = .ok (some (4, applyOffset)) t at decoded
  have r10At : t.regs.get? .x10 = some s.span := by
    simpa [t, midway, advance, read_put_other] using h.atBase
  have r5At : t.regs.get? .x5 = some (offsetWord s) := by
    simp [t, midway, advance, read_put, read_put_other]
  have lhs : (rX_bits (r 10)).run stage = .ok s.span stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read stage .x10 _ (inStage t _ _ _ (by decide) r10At)]
  have rhs : (rX_bits (r 5)).run stage = .ok (offsetWord s) stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read stage .x5 _ (inStage t _ _ _ (by decide) r5At)]
  have effect : (scalar applyOffset).run stage =
      .ok (.Retire_Success ()) (put stage .x10 (s.span + offsetWord s)) := by
    change (execute_RTYPE (r 5) (r 10) (r 10) .ADD).run stage = _
    simp only [execute_RTYPE, run_bind, lhs, rhs, run_pure]
    rfl
  have seen : (observed applyOffset).run t = .ok (event l.actualEntry 4) t := by
    simp only [observed, run_bind, show (get_arch_pc ()).run t = .ok _ t from run_read _ _ _ pc, run_pure]
    rfl
  have ready : (put stage .x10 (s.span + offsetWord s)).regs.get? .nextPC = some next :=
    (read_put_other _ .x10 .nextPC _ (by decide)).trans (read_put _ _ _)
  apply stepFinish pc decoded seen _ ready
  change (scalar applyOffset).run (put t .nextPC (address (address l.actualEntry 4) 4)) = _
  rw [addressAdd]
  exact effect

private theorem headTrace (l : Load .linuxRV) (s : Guest) :
    alignedHead .linuxRV (alignedKey l s) =
      [readAt l.actualEntry 0 (address s.countPointer 8) 8, event l.actualEntry 4] := rfl

private theorem projected (l sub : Load .linuxRV) (s : Guest)
    (entry : sub.actualEntry = address l.actualEntry 8) (call : sub.actualCall = l.actualCall) :
    key sub (afterPrefix l s) = suffixKey .linuxRV (alignedKey l s) := by
  simp [alignedKey, key, suffixKey, prefixSize, entry, callReturn, call]

private theorem prefixAwayAt {l s} (h : AlignedLoaded l s) (i : Nat) (fit : i < 168) :
    address l.actualEntry i ≠ callReturn l := by
  obtain ⟨_, g, _⟩ := h.geometry
  exact prefixAway g i fit

private theorem splitRun {l s} (h : AlignedLoaded l s) {m trace}
    (r : Executes trace s.machine m) (atReturn : m.regs.get? .PC = some (callReturn l)) :
    ∃ tail, Executes tail (afterPrefix l s).machine m ∧
      trace = alignedHead .linuxRV (alignedKey l s) ++ tail := by
  have midPC : (midway l s).regs.get? .PC = some (address l.actualEntry 4) := read_put _ _ _
  cases r with
  | stop =>
    exact False.elim (prefixAwayAt h 0 (by decide)
      (by simpa [address] using Option.some.inj (h.pc.symm.trans atReturn)))
  | next _ step rest =>
    obtain ⟨seen, same⟩ := EStateM.Result.ok.inj ((firstStep h).symm.trans step)
    cases Option.some.inj seen
    cases same
    cases rest with
    | stop =>
      exact False.elim (prefixAwayAt h 4 (by decide) (Option.some.inj (midPC.symm.trans atReturn)))
    | next _ step suffix =>
      obtain ⟨seen, same⟩ := EStateM.Result.ok.inj ((secondStep h).symm.trans step)
      cases Option.some.inj seen
      cases same
      exact ⟨_, suffix, rfl⟩

theorem linux_aligned_equal : LinuxAlignedExpected := by
  unfold LinuxAlignedExpected alignedModel
  refine alignedEqual linux_equal rfl _ _ _ _ _ ?_ ?_ ?_
  · intro l s h
    obtain ⟨n, g, _⟩ := h.geometry
    exact ⟨s.span, offsetWord s, n, g⟩
  · intro l s h
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    have resume : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix l s, loaded, projected l sub s pc call, ?_⟩
    intro tail t r
    obtain ⟨⟨m, shape, run, ret⟩, early⟩ := r
    have pc0 : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
      simpa [address] using h.pc
    have pc4 : (midway l s).regs.get? .PC = some (address l.actualEntry 4) := read_put _ _ _
    change AlignedRun l s (alignedHead .linuxRV (alignedKey l s) ++ tail) t
    rw [headTrace]
    refine ⟨⟨m, shape, .next pc0 (firstStep h) (.next pc4 (secondStep h) run), ret.trans (congrArg some resume)⟩, ?_⟩
    intro e inTrace
    simp only [List.cons_append, List.nil_append, List.mem_cons] at inTrace
    rcases inTrace with rfl | rfl | rest
    · exact prefixAwayAt h 0 (by decide)
    · exact prefixAwayAt h 4 (by decide)
    · simpa [resume] using early e rest
  · intro l s events t h r
    obtain ⟨sub, pc, call, loaded⟩ := h.body
    obtain ⟨⟨m, shape, run, ret⟩, early⟩ := r
    obtain ⟨tail, work, eventsEq⟩ := splitRun h run ret
    have resume : callReturn sub = callReturn l := by simp [callReturn, call]
    refine ⟨sub, afterPrefix l s, tail, loaded, projected l sub s pc call,
      ⟨⟨m, shape, work, by simpa [resume] using ret⟩, ?_⟩, eventsEq, rfl, ?_, ?_⟩
    · intro e seen
      rw [resume]
      exact early e (eventsEq ▸ List.mem_append.mpr (Or.inr seen))
    · intro perm
      exact frame_trans (prefixFrame l s) perm
    · intro abi
      exact ⟨by simpa [shape] using ret, controls_trans (prefixFrame l s).1 abi.2⟩

private theorem patchCongr {x y : RAMMachine} (eq : x.mem = y.mem) (p v : Address) :
    (patchWord x p v).mem = (patchWord y p v).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing x y with
  | nil => exact eq
  | cons i rest ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    simp only [patchRAM,eq]

private theorem prefixMemory (l : Load .linuxRV) (s : Guest) (k : Public) :
    specMemory (suffixKey .linuxRV k) (afterPrefix l s) = specMemory k s := by
  have same : (afterPrefix l s).machine.mem = s.machine.mem := rfl
  have result : results (suffixKey .linuxRV k) = results k := rfl
  unfold specMemory
  rw [result]
  cases (results k).2 with
  | none => exact same
  | some words =>
    rcases words with ⟨tag,start,stop⟩
    dsimp only
    exact patchCongr (patchCongr (patchCongr same _ _) _ _) _ _

/-- The caller needs the concrete state and the exact nested trace at the aligned
entry, including the descriptor offset load. -/
theorem alignedExec {l s} (h : AlignedLoaded l s) :
    let k := alignedKey l s
    ∃ t, AlignedRun l s (alignedModel.trace k) {(afterPrefix l s) with machine := t} ∧
      t.regs.get? .PC = some (callReturn l) ∧ t.regs.get? .x10 = some (results k).1 ∧
      ProtectedFrame s.footprint s.machine t ∧ t.mem = specMemory k s := by
  dsimp only
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  have resume : callReturn sub = callReturn l := by simp [callReturn, call]
  obtain ⟨t,r,_,status,frame,mem⟩ := modelExec loaded
  have keyEq := projected l sub s pc call
  rw [keyEq] at status mem
  obtain ⟨⟨m, shape, run, ret⟩, early⟩ := r
  subst t
  refine ⟨m,?_,ret.trans (congrArg some resume),status,frame_trans (prefixFrame l s) frame,?_⟩
  case refine_2 => exact mem.trans (prefixMemory l s _)
  let tail := trace (key sub (afterPrefix l s))
  change AlignedRun l s
    (alignedHead .linuxRV (alignedKey l s) ++ trace (suffixKey .linuxRV (alignedKey l s)))
    {(afterPrefix l s) with machine := m}
  rw [← keyEq]
  have pc0 : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [address] using h.pc
  have pc4 : (midway l s).regs.get? .PC = some (address l.actualEntry 4) := read_put _ _ _
  rw [headTrace]
  refine ⟨⟨m, rfl, .next pc0 (firstStep h) (.next pc4 (secondStep h) run), ret.trans (congrArg some resume)⟩, ?_⟩
  intro e inTrace
  simp only [List.cons_append, List.nil_append, List.mem_cons] at inTrace
  rcases inTrace with rfl | rfl | rest
  · exact prefixAwayAt h 0 (by decide)
  · exact prefixAwayAt h 4 (by decide)
  · simpa [resume] using early e rest

end Quic.DerNext.RISCV64
