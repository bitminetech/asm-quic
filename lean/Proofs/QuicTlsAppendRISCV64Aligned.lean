import Expected.QuicTlsAppendRISCV64Aligned
import Proofs.QuicTlsAppendRISCV64Equal
import Proofs.QuicTlsAppendAligned

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private def loadOffset : instruction := .LOAD (8, r 12, r 5, false, 8)
private def applyOffset : instruction := .RTYPE (r 5, r 11, r 11, .ADD)

private theorem runDecodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decodePrefix (m : RAMMachine) (i : Nat) (hi : i ∈ [0,4])
    (landing : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (prefixHalfword (i+2) ++ prefixHalfword i)).run m =
      .ok (if i = 0 then loadOffset else applyOffset) m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, Quic.RISCV64.LinuxRAM.run_map,
       runDecodeReg, pauseEnabled, landing, ↓reduceIte]
     rfl)

private theorem fetchPrefix (h : AlignedLoaded l s) (fr : ResidentFrame s.footprint s.machine m)
    (i : Nat) (hi : i ∈ [0,4]) (pc : m.regs.get? .PC = some (atOffset l.actualEntry i)) :
    fetchDecode.run m = .ok (some (if i = 0 then loadOffset else applyOffset)) m := by
  have even : i % 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  have aligned : Sail.BitVec.access (atOffset l.actualEntry i) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have baseEven : l.actualEntry.toNat % 2 = 0 := by have := h.entryAligned; omega
    simp [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ∣ 2^64 by decide), Nat.add_mod, baseEven, even]
  have fetched := fetch_from_mapping (atOffset l.actualEntry i) (prefixHalfword i) (prefixHalfword (i+2))
    pc aligned (zca_of_frame fr.protectedFrame h.misa)
    (initialFetchGranules_to_fetchGranules (h.fetchGrant m fr i hi))
  have notCompressed : ¬ isRVC (prefixHalfword i) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  have landing := landing_disabled_of_frame fr.protectedFrame h.misa h.senvcfg h.menvcfg h.user
  simp only [fetchDecode, run_bind, fetched, notCompressed, Bool.false_eq_true, if_false,
    decodePrefix m i hi landing, run_pure]

private theorem advanceFrame (fp : Nat → Prop) (m : RAMMachine) (d : Register) (dst : RegisterType d)
    (pc : Word) (scratch : ScratchRegister d) :
    ResidentFrame fp m (advance m d dst pc) := by
  unfold advance
  exact resident_trans (resident_put _ _ _ _ (by simp [ScratchRegister]))
    (resident_trans (resident_put _ _ _ _ scratch) (resident_put _ _ _ _ (by simp [ScratchRegister])))

private theorem descriptorReg (l : Load .linuxRV) (s : Guest) :
    reg (afterPrefix l s).machine .x12 = reg s.machine .x12 := by
  unfold reg afterPrefix midway advance
  simp only [read_put_other _ _ _ _ (show Register.x12 ≠ .PC by decide),
    read_put_other _ _ _ _ (show Register.x12 ≠ .x11 by decide),
    read_put_other _ _ _ _ (show Register.x12 ≠ .nextPC by decide),
    read_put_other _ _ _ _ (show Register.x12 ≠ .x5 by decide)]

private theorem stagedRead (m : RAMMachine) (pc : Word) (d : Register) [Inhabited (RegisterType d)]
    (present : (m.regs.get? d).isSome) (other : d ≠ .nextPC) :
    (put m .nextPC pc).regs.get? d = some (reg m d) := by
  rw [read_put_other _ _ _ _ other]
  unfold reg
  cases hh : m.regs.get? d <;> simp [hh] at present ⊢

private theorem prefixStep (pc : m.regs.get? .PC = some site) (ins : instruction)
    (fetch : fetchDecode.run m = .ok (some ins) m)
    (obs : (observe ins).run m = .ok e m)
    (dst : Register) (value : RegisterType dst) (other : Register.nextPC ≠ dst)
    (effect : (execute ins).run (put m .nextPC (site + 4)) =
      .ok (.Retire_Success ()) (put (put m .nextPC (site + 4)) dst value)) :
    fetchedStep.run m = .ok (some e) (advance m dst value (site + 4)) := by
  have next := (read_put_other _ _ _ value other).trans (read_put m .nextPC (site + 4))
  have retired : (retireDecoded execute 4 ins).run m = .ok true (advance m dst value (site + 4)) :=
    retire_decoded execute 4 ins _ (site + 4) pc effect next
  simp only [fetchedStep, run_bind, fetch, obs, retired, if_true, run_pure]

private theorem firstStep (h : AlignedLoaded l s) :
    fetchedStep.run s.machine =
      .ok (some (readAt l.actualEntry 0 (offsetAddress s) 8)) (midway l s) := by
  let m := s.machine
  let stage := put m .nextPC (atOffset l.actualEntry 4)
  have atBase : m.regs.get? .PC = some (atOffset l.actualEntry 0) := by simpa [atOffset] using h.pc
  have decoded := fetchPrefix h (resident_refl _ _) 0 (by simp) atBase
  have base : m.regs.get? .x12 = some (reg m .x12) := by
    have hh : (m.regs.get? .x12).isSome := h.registers .x12 (by simp)
    unfold reg
    cases hv : m.regs.get? .x12 <;> simp [hv] at hh ⊢
  have regsRead : (rX_bits (r 12#5)).run m = .ok (reg m .x12) m := by
    have rr := run_read m .x12 _ base
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using rr
  have seen : (observe loadOffset).run m = .ok (readAt l.actualEntry 0 (offsetAddress s) 8) m := by
    have pc : (get_arch_pc ()).run m = .ok (atOffset l.actualEntry 0) m := run_read _ _ _ atBase
    simp [loadOffset, observe, pc, regsRead, run_bind, Quic.RISCV64.LinuxRAM.run_map, run_pure,
      readAt, offsetAddress, atOffset]
    rfl
  have fr : ResidentFrame s.footprint m stage := resident_put _ _ _ _ (by simp [ScratchRegister])
  obtain ⟨status, statusReg, mp⟩ := h.mstatus
  have atStatus : stage.regs.get? .mstatus = some status := by
    rw [← fr.regs .mstatus (by simp [ScratchRegister])]
    exact statusReg
  have user : stage.regs.get? .cur_privilege = some .User := by
    rw [← fr.regs .cur_privilege (by simp [ScratchRegister])]
    exact h.user
  obtain ⟨mode, translation⟩ := h.mode stage fr.regs
  obtain ⟨ram, unmasked⟩ := h.offsetRead stage fr
  have stageReg : stage.regs.get? .x12 = some (reg m .x12) :=
    (read_put_other _ _ _ _ (by decide)).trans base
  have stageRead : (rX_bits (r 12#5)).run stage = .ok (reg m .x12) stage := by
    have rr := run_read stage .x12 _ stageReg
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using rr
  have aligned : (offsetAddress s).toNat % 8 = 0 := by
    have hd : (reg m .x12).toNat % 8 = 0 := by
      have hh := h.geometry.descriptorAligned
      simpa [alignedKey, key, descriptorReg] using hh
    simp [offsetAddress, atOffset, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 8 ∣ 2^64 by decide),
      Nat.add_mod, hd, m]
  have memory := registerWordRead _ stageRead unmasked status mode atStatus mp user translation ram aligned
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
  have effect : (execute loadOffset).run stage = .ok (.Retire_Success ()) (put stage .x5 (offsetWord s)) := by
    change (execute_LOAD 8 (r 12) (r 5) false 8).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [memory]
    have signed : ∀ data : Word, extend_value false data = data := by
      intro data
      simp [extend_value, sign_extend, Sail.BitVec.signExtend]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    have write (v : Word) : (wX_bits (r 5) v).run stage = .ok () (put stage .x5 v) :=
      G.write .t0 stage v
    simp only [signed, run_bind]
    erw [write]
    rfl
  exact prefixStep h.pc loadOffset decoded seen .x5 (offsetWord s) (by decide) effect

private theorem secondStep (h : AlignedLoaded l s) :
    fetchedStep.run (midway l s) = .ok (some (plain l.actualEntry 4)) (afterPrefix l s).machine := by
  let m := midway l s
  let stage := put m .nextPC (atOffset l.actualEntry 8)
  have pc : m.regs.get? .PC = some (atOffset l.actualEntry 4) := read_put _ _ _
  have fr : ResidentFrame s.footprint s.machine m :=
    advanceFrame _ _ _ _ _ (by simp [ScratchRegister])
  have decoded := fetchPrefix h fr 4 (by simp) pc
  have pcRead : (get_arch_pc ()).run m = .ok (atOffset l.actualEntry 4) m := run_read _ _ _ pc
  have seen : (observe applyOffset).run m = .ok (plain l.actualEntry 4) m := by
    simp [applyOffset, observe, pcRead, run_bind, Quic.RISCV64.LinuxRAM.run_map, run_pure, plain]
  have mid5 : m.regs.get? .x5 = some (offsetWord s) := by
    unfold m midway advance
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have mid11 : m.regs.get? .x11 = some (reg s.machine .x11) := by
    unfold m midway advance
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact stagedRead _ _ .x11 (h.registers .x11 (by simp)) (by decide)
  have reg5 : stage.regs.get? .x5 = some (offsetWord s) :=
    (read_put_other _ _ _ _ (by decide)).trans mid5
  have reg11 : stage.regs.get? .x11 = some (reg s.machine .x11) :=
    (read_put_other _ _ _ _ (by decide)).trans mid11
  have read5 : (rX_bits (r 5#5)).run stage = .ok (offsetWord s) stage := by
    have rr := run_read stage .x5 _ reg5
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using rr
  have read11 : (rX_bits (r 11#5)).run stage = .ok (reg s.machine .x11) stage := by
    have rr := run_read stage .x11 _ reg11
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using rr
  have effect : (execute applyOffset).run stage =
      .ok (.Retire_Success ()) (put stage .x11 (reg s.machine .x11 + offsetWord s)) := by
    change (execute_RTYPE (r 5) (r 11) (r 11) .ADD).run stage = _
    have write (v : Word) : (wX_bits (r 11#5) v).run stage = .ok () (put stage .x11 v) :=
      G.write .a1 stage v
    simp [execute_RTYPE, read11, read5, Quic.RISCV64.LinuxRAM.run_map, write, RETIRE_SUCCESS]
  have next : atOffset l.actualEntry 4 + 4 = atOffset l.actualEntry 8 := offset_add l.actualEntry 4 4
  have effect' : (execute applyOffset).run (put m .nextPC (atOffset l.actualEntry 4 + 4)) =
      .ok (.Retire_Success ())
        (put (put m .nextPC (atOffset l.actualEntry 4 + 4)) .x11 (reg s.machine .x11 + offsetWord s)) := by
    rw [next]
    exact effect
  simpa only [next] using prefixStep pc applyOffset decoded seen .x11 _ (by decide) effect'

private theorem projected (l sub : Load .linuxRV) (s : Guest)
    (entry : sub.actualEntry = atOffset l.actualEntry 8) (call : sub.actualCall = l.actualCall) :
    key sub (afterPrefix l s) = suffixKey .linuxRV (alignedKey l s) := by
  simp [key, alignedKey, suffixKey, prefixSize, entry, continuation, call, afterPrefix]

private theorem frameTransfer (l : Load .linuxRV) (s t : Guest) (h : frame (afterPrefix l s) t) :
    frame s t := by
  have first : ResidentFrame s.footprint s.machine (midway l s) :=
    advanceFrame _ _ _ _ _ (by simp [ScratchRegister])
  have second : ResidentFrame s.footprint (midway l s) (afterPrefix l s).machine :=
    advanceFrame _ _ _ _ _ (by simp [ScratchRegister])
  obtain ⟨stable, shell, metadata⟩ := h
  refine ⟨resident_trans (resident_trans first second) stable, ?_, ?_⟩
  · exact Shell.trans (show Shell s.machine (afterPrefix l s).machine from rfl) shell
  · cases s
    cases t
    simp_all [afterPrefix]

private theorem seen (l : Load .linuxRV) (s : Guest) :
    prefixTrace .linuxRV (alignedKey l s) =
      [readAt l.actualEntry 0 (offsetAddress s) 8, plain l.actualEntry 4] := by
  simp [prefixTrace, prefixSites, prefixSize, alignedKey, key, readAt, plain, offsetAddress, descriptorReg]

private theorem splitPrefix (h : AlignedLoaded l s) (steps : Steps (continuation l) s.machine events m) :
    ∃ tail, events = prefixTrace .linuxRV (alignedKey l s) ++ tail ∧
      Steps (continuation l) (afterPrefix l s).machine tail m := by
  have firstAway : atOffset l.actualEntry 0 ≠ continuation l :=
    prefixAway h.geometry (show 0 ∈ prefixSites .linuxRV by decide)
  have secondAway : atOffset l.actualEntry 4 ≠ continuation l :=
    prefixAway h.geometry (show 4 ∈ prefixSites .linuxRV by decide)
  cases steps with
  | returned _ pc =>
    exact (firstAway (by simpa [h.pc, atOffset] using Option.some.inj (h.pc.symm.trans pc))).elim
  | step _ stepped rest =>
    obtain ⟨ev, mid⟩ := EStateM.Result.ok.inj (stepped.symm.trans (firstStep h))
    cases Option.some.inj ev
    subst mid
    cases rest with
    | returned _ pc =>
      have actual : (midway l s).regs.get? .PC = some (atOffset l.actualEntry 4) := read_put _ _ _
      exact (secondAway (Option.some.inj (actual.symm.trans pc))).elim
    | step _ stepped rest =>
      obtain ⟨ev, mid⟩ := EStateM.Result.ok.inj (stepped.symm.trans (secondStep h))
      cases Option.some.inj ev
      subst mid
      exact ⟨_, by rw [seen]; rfl, rest⟩

private theorem baseline : Equal (requirements registered) := by
  unfold registered
  refine alignedEqual _ _ _ _ _ linux_equal rfl rfl (fun _ _ h => ⟨h.geometry, h.borrowed⟩) ?_ ?_
  · intro l s h
    obtain ⟨sub, _, call, loaded⟩ := h.body
    have ret : continuation sub = continuation l := by simp [continuation, call]
    have away (i) (hi : i ∈ prefixSites .linuxRV) :
        atOffset l.actualEntry i ≠ continuation l := prefixAway h.geometry hi
    have first : s.machine.regs.get? .PC ≠ some (continuation l) := by
      rw [h.pc]
      intro e
      exact away 0 (by decide) (by simpa [atOffset] using Option.some.inj e)
    have second : (midway l s).regs.get? .PC ≠ some (continuation l) := by
      rw [show (midway l s).regs.get? .PC = some (atOffset l.actualEntry 4) from read_put _ _ _]
      exact fun e => away 4 (by decide) (Option.some.inj e)
    refine ⟨sub, afterPrefix l s, loaded, ?_⟩
    intro tail t r
    have endSteps := r.1
    rw [ret] at endSteps
    refine ⟨?_, ?_⟩
    · rw [seen]
      exact .step first (firstStep h) (.step second (secondStep h) endSteps)
    · cases s
      cases t
      simpa [afterPrefix] using r.2
  · intro l s events t h r
    obtain ⟨sub, loc, call, loaded⟩ := h.body
    obtain ⟨tail, obs, step⟩ := splitPrefix h r.1
    have ret : continuation sub = continuation l := by simp [continuation, call]
    refine ⟨sub, afterPrefix l s, tail, loc, loaded, projected l sub s loc call, ?_, obs,
      rfl, rfl, frameTransfer l s t, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [ret]
        exact step
      · cases s
        cases t
        simpa [afterPrefix] using r.2
    · rintro ⟨returns, frame⟩
      exact ⟨ret ▸ returns, frameTransfer l s t frame⟩

theorem linux_aligned_equal : LinuxAlignedExpected := baseline

end Quic.TlsAppend.RISCV64
