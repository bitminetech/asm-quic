import Proofs.RISCV64ResidentWord
import Expected.QuicOnVNRISCV64Aligned
import Proofs.QuicOnVNRISCV64Equal
import Proofs.QuicOnVNAligned

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private def loadOffset : instruction := .LOAD (8, .Regidx 12, .Regidx 5, false, 8)
private def applyOffset : instruction := .RTYPE (.Regidx 5, .Regidx 10, .Regidx 10, .ADD)

private def midway (l : Load .linuxRV) (s : State) : RAMMachine :=
  let next := atOffset l.actualEntry 4
  put (put (put s.cpu .nextPC next) .x5 (offsetWord s)) .PC next

private def headTrace (k : Public) : List Observation :=
  [⟨⟨.fetch, k.entry, 4⟩, some (atOffset k.extent 8, 8), none⟩,
   ⟨⟨.fetch, atOffset k.entry 4, 4⟩, none, none⟩]

private theorem valuePresent (m : RAMMachine) (r : Register) [Inhabited (RegisterType r)]
    (h : regPresent m r) : m.regs.get? r = some (reg m r) := by
  simp only [regPresent] at h
  unfold reg
  cases e : m.regs.get? r
  · simp [e] at h
  · rfl

private theorem read12 (m : RAMMachine) (h : regPresent m .x12) :
    (rX_bits (.Regidx 12)).run m = .ok (reg m .x12) m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m _ _ (valuePresent m .x12 h)] <;> rfl

private theorem read10 (m : RAMMachine) (h : regPresent m .x10) :
    (rX_bits (.Regidx 10)).run m = .ok (reg m .x10) m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m _ _ (valuePresent m .x10 h)] <;> rfl

private theorem read5 (m : RAMMachine) (x : Word) (h : m.regs.get? .x5 = some x) :
    (rX_bits (.Regidx 5)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m _ _ h] <;> rfl

private theorem descriptorReg (s : State) :
    reg (afterPrefix s).cpu .x12 = reg s.cpu .x12 := by
  unfold afterPrefix reg
  simp [read_put_other]

private theorem connReg (s : State) :
    reg (afterPrefix s).cpu .x11 = reg s.cpu .x11 := by
  unfold afterPrefix reg
  simp [read_put_other]

private theorem decodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem prefixFrame (s : State) : frame s (afterPrefix s) := by
  refine ⟨?_, rfl, rfl⟩
  unfold afterPrefix
  exact controls_trans (controls_put_scratch _ .x5 _ (by simp [ScratchRegister]))
    (controls_trans (controls_put_scratch _ .x10 _ (by simp [ScratchRegister]))
      (controls_trans (controls_put_scratch _ .nextPC _ (by simp [ScratchRegister]))
        (controls_put_scratch _ .PC _ (by simp [ScratchRegister]))))

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem fetchAt (h : AlignedLoaded l s) (f : ResidentFrame s.footprint s.cpu live)
    (i : Nat) (site : i = 0 ∨ i = 4)
    (pc : live.regs.get? .PC = some (atOffset l.actualEntry i)) :
    fetchDecode.run live = .ok (some (4, if i = 0 then loadOffset else applyOffset)) live := by
  have hi : i ∈ [0,4] := by simpa using site
  have pmod : (atOffset l.actualEntry i).toNat % 2 = 0 := by
    have entry := h.aligned
    rcases site with rfl | rfl <;>
      simp [atOffset, BitVec.toNat_add] <;> omega
  have compressed := zca_of_frame f.protectedFrame h.misa
  have grant := initialFetchGranules_to_fetchGranules (h.fetch live f i hi)
  have got := fetch_from_mapping (atOffset l.actualEntry i) (prefixHalfword i)
    (prefixHalfword (i+2)) pc (halfword_aligned_of_toNat _ pmod) compressed grant
  unfold fetchDecode
  rw [run_bind, got]
  obtain ⟨sub, _, _, loaded⟩ := h.body
  have prior := (prefixFrame s).1
  have se := (prior .senvcfg (by simp [ScratchRegister])).trans loaded.senvcfg
  have me := (prior .menvcfg (by simp [ScratchRegister])).trans loaded.menvcfg
  have landing := landing_disabled_of_frame f.protectedFrame h.misa se me h.user
  have pause : (currentlyEnabled .Ext_Zihintpause).run live = .ok true live := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  have base0 : isRVC (prefixHalfword 0) = false := by decide
  have base4 : isRVC (prefixHalfword 4) = false := by decide
  rcases site with rfl | rfl
  all_goals
    simp only [base0, base4, Bool.false_eq_true, if_false, run_bind, run_pure]
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg, pause, landing, ↓reduceIte]
    rfl

private theorem firstStep (h : AlignedLoaded l s) :
    (retireFetched execute).run s.cpu = .ok true (midway l s) := by
  let next := atOffset l.actualEntry 4
  let stage := put s.cpu .nextPC next
  let ptr := reg s.cpu .x12
  have wherePC : s.cpu.regs.get? .PC = some (atOffset l.actualEntry 0) := by
    simpa [atOffset] using h.pc
  have fetched := fetchAt h (resident_refl s.footprint s.cpu) 0 (Or.inl rfl) wherePC
  change fetchDecode.run s.cpu = .ok (some (4, loadOffset)) s.cpu at fetched
  have f := resident_put s.footprint s.cpu .nextPC next (by simp [ScratchRegister])
  obtain ⟨status, ms, mp⟩ := h.mstatus
  have liveStatus : stage.regs.get? .mstatus = some status := by
    rw [← f.1 .mstatus (by simp [ScratchRegister])]
    exact ms
  have user : stage.regs.get? .cur_privilege = some .User := by
    rw [← f.1 .cur_privilege (by simp [ScratchRegister])]
    exact h.user
  obtain ⟨mode, translation⟩ := h.mode stage f.1
  obtain ⟨ram, unmasked⟩ := h.descriptor stage f 8 (by simp)
  have present : regPresent stage .x12 := by
    unfold regPresent stage
    rw [read_put_other _ _ _ _ (by decide)]
    exact h.registers _ (by simp)
  have src := read12 stage present
  change (rX_bits (.Regidx 12)).run stage = .ok (reg stage .x12) stage at src
  rw [show reg stage .x12 = ptr by
    simp [stage, ptr, reg, read_put_other]] at src
  have aligned : (ptr + 8).toNat % 8 = 0 := by
    obtain ⟨n, g, _, _⟩ := h.geometry
    have size := g.extentAlign
    change (reg (afterPrefix s).cpu .x12).toNat % 8 = 0 at size
    rw [descriptorReg] at size
    change ((reg s.cpu .x12).toNat + 8) % 2^64 % 8 = 0
    omega
  have reading := registerWordRead (.Regidx 12) src unmasked status mode liveStatus
    mp user translation ram aligned
  have liveRead : mappedBytes (view s stage) (ptr + 8#64) 8 = offsetWord s := rfl
  rw [liveRead] at reading
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
  have signed (word : Word) : extend_value false word = word := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  have effect : (execute loadOffset).run stage = .ok (.Retire_Success ()) (put stage .x5 (offsetWord s)) := by
    change (execute_LOAD 8 (.Regidx 12) (.Regidx 5) false 8).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [reading]
    change (wX_bits (.Regidx 5) (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [signed, run_bind]
    rfl
  have nextPC : (put stage .x5 (offsetWord s)).regs.get? .nextPC = some next := by
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  exact retire_of_fetchDecode _ _ _ _ _ _ h.pc fetched effect nextPC

private theorem secondStep (h : AlignedLoaded l s) :
    (retireFetched execute).run (midway l s) = .ok true (afterPrefix s).cpu := by
  let middle := midway l s
  let next := atOffset l.actualEntry 8
  let stage := put middle .nextPC next
  have pc : middle.regs.get? .PC = some (atOffset l.actualEntry 4) := read_put _ _ _
  have f : ResidentFrame s.footprint s.cpu middle := by
    exact resident_trans (resident_trans (resident_put _ _ _ _ (by simp [ScratchRegister]))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))) (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have fetched := fetchAt h f 4 (Or.inr rfl) pc
  change fetchDecode.run middle = .ok (some (4, applyOffset)) middle at fetched
  have value : reg stage .x10 = reg s.cpu .x10 := by
    simp [stage, middle, midway, reg, read_put_other]
  have present : regPresent stage .x10 := by
    simpa [stage, middle, midway, regPresent, read_put_other] using h.registers .x10 (by simp)
  have lhs := read10 stage present
  rw [value] at lhs
  have rhs := read5 stage (offsetWord s) (by
    simp [stage, middle, midway, read_put_other, read_put])
  change (rX_bits (.Regidx 10#5)).run stage = _ at lhs
  change (rX_bits (.Regidx 5#5)).run stage = _ at rhs
  let result := put stage .x10 (reg s.cpu .x10 + offsetWord s)
  have effect : (execute applyOffset).run stage = .ok (.Retire_Success ()) result := by
    change (execute_RTYPE (.Regidx 5) (.Regidx 10) (.Regidx 10) .ADD).run stage = _
    simp [execute_RTYPE, lhs, rhs, Quic.RISCV64.LinuxRAM.run_map, RETIRE_SUCCESS, result] <;> rfl
  have nextPC : result.regs.get? .nextPC = some next := by
    rw [show result = put stage .x10 _ from rfl, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have effect' : (execute applyOffset).run (put middle .nextPC (atOffset l.actualEntry 4 + BitVec.ofNat 64 4)) =
      .ok (.Retire_Success ()) result := by
    rw [show atOffset l.actualEntry 4 + BitVec.ofNat 64 4 = next from addOffsets _ _ _]
    exact effect
  have retired := retire_of_fetchDecode _ _ _ _ _ _ pc fetched effect' nextPC
  rw [retired]
  congr 1
  have initialPC : reg s.cpu .PC = l.actualEntry := by simp [reg, h.pc]
  simp only [result, stage, middle, midway, afterPrefix, initialPC, put]
  congr 1
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases hpc : Register.PC = r
  · subst r; simp [next]
  by_cases hp : Register.nextPC = r
  · subst r; simp [Std.ExtDHashMap.get?_insert, next]
  by_cases h10 : Register.x10 = r
  · subst r; simp [Std.ExtDHashMap.get?_insert, next]
  by_cases h5 : Register.x5 = r <;> simp [hpc, hp, h10, h5, Std.ExtDHashMap.get?_insert]

private theorem observed (l : Load .linuxRV) (s : State) :
    [prefixObserve s.cpu l.actualEntry true, prefixObserve (midway l s) (atOffset l.actualEntry 4) false] =
      headTrace (alignedKey l s) := by
  simp [headTrace, prefixObserve, alignedKey, key, descriptorReg]

private theorem frameTrans {s u t : State} (a : frame s u) (b : frame u t) : frame s t := by
  refine ⟨controls_trans a.1 b.1, ?_, ?_⟩
  · exact (congrArg (fun (v : RAMMachine) => {v with regs := s.cpu.regs, mem := s.cpu.mem})
      b.2.1).trans a.2.1
  · exact (congrArg (fun (v : State) => {v with cpu := s.cpu}) b.2.2).trans a.2.2

private theorem composePrefix (l : Load .linuxRV) (s : State) (h : AlignedLoaded l s) :
    ∃ sub mid, machine.entry sub mid ∧ ∀ trace t, machine.run sub mid trace t →
      AlignedSteps l s (headTrace (alignedKey l s) ++ trace) t := by
  obtain ⟨sub, pc, call, body⟩ := h.body
  obtain ⟨_, geometry, _⟩ := h.geometry
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  have away (i : Nat) (fit : i < 146) : atOffset l.actualEntry i ≠ returnAddress l :=
    prefixAway geometry i fit
  have firstAway : l.actualEntry ≠ returnAddress l := by simpa [atOffset] using away 0 (by decide)
  have firstPC : s.cpu.regs.get? .PC = some (atOffset l.actualEntry 0) := by
    simpa [atOffset] using h.pc
  have secondPC : (midway l s).regs.get? .PC = some (atOffset l.actualEntry 4) := read_put _ _ _
  have f : ResidentFrame s.footprint s.cpu (midway l s) := by
    exact resident_trans (resident_trans (resident_put _ _ _ _ (by simp [ScratchRegister]))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))) (resident_put _ _ _ _ (by simp [ScratchRegister]))
  refine ⟨sub, afterPrefix s, body, ?_⟩
  intro tail t run
  refine ⟨4, loadOffset, 4, applyOffset, midway l s, (afterPrefix s).cpu, tail, h.pc, firstAway,
    fetchAt h (resident_refl _ _) 0 (Or.inl rfl) firstPC, firstStep h, secondPC, away 4 (by decide),
    fetchAt h f 4 (Or.inr rfl) secondPC, secondStep h, ?_, ?_⟩
  · rw [← pc, ← resume]
    exact run
  · rw [← observed l s]
    rfl

private theorem equalPatchedMemory (physical : Word → Word) (writes : List (Nat × Word))
    (a b : RAMMachine) (mem : a.mem = b.mem) :
    (writes.foldl (fun m (i,w) => patchWord m (physical (BitVec.ofNat 64 i)) w) a).mem =
      (writes.foldl (fun m (i,w) => patchWord m (physical (BitVec.ofNat 64 i)) w) b).mem := by
  induction writes generalizing a b with
  | nil => exact mem
  | cons w rest ih =>
    rcases w with ⟨i,v⟩
    exact ih _ _ (memPatch _ _ mem _ _)

private theorem splitPrefix (l : Load .linuxRV) (s : State)
    (trace : List Observation) (t : State) (h : AlignedLoaded l s) (r : AlignedSteps l s trace t) :
    ∃ sub mid tail, machine.entry sub mid ∧ machine.run sub mid tail t ∧
      trace = headTrace (alignedKey l s) ++ tail ∧
      key sub mid = {(alignedKey l s) with entry := atOffset (alignedKey l s).entry (prefixLength .linuxRV)} ∧
      mid.cpu.mem = s.cpu.mem ∧
      machine.expectedMemory sub mid = applyWrites s
        (referenceWrites (alignedKey l s).bytes (readConnection (read s) (alignedKey l s).conn)) ∧
      (machine.returned sub mid t → machine.returned l s t) := by
  obtain ⟨sub, pc, call, loaded⟩ := h.body
  obtain ⟨_, _, _, _, a, b, tail, _, _, _, retired, _, _, _, retired', run, rfl⟩ := r
  cases (EStateM.Result.ok.inj ((firstStep h).symm.trans retired)).2
  cases (EStateM.Result.ok.inj ((secondStep h).symm.trans retired')).2
  have resume : returnAddress sub = returnAddress l := by simp [returnAddress, call]
  refine ⟨sub, afterPrefix s, tail, loaded, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change Steps sub.actualEntry (returnAddress sub) (afterPrefix s) tail t
    rwa [pc, resume]
  · rw [← observed l s]
    rfl
  · simp only [alignedKey, key, pc, resume, prefixLength]
  · have reads : read (afterPrefix s) = read s := rfl
    have mapping : (afterPrefix s).physical = s.physical := rfl
    simp only [Machine.expectedMemory, machine, alignedKey, key, applyWrites, connReg, reads, mapping]
    exact equalPatchedMemory (s.physical ∘ (reg s.cpu .x11 + ·)) _ _ _ rfl
  · rintro ⟨pc, fr⟩
    exact ⟨pc.trans (congrArg some resume), frameTrans (prefixFrame s) fr⟩

theorem linux_aligned_equal : LinuxAlignedEqual := by
  refine alignedEqual linux_equal _ AlignedLoaded alignedKey AlignedSteps alignedInput
    headTrace ?_ ?_ (by intro k; change 2 ≤ 2; decide) composePrefix splitPrefix
  · intro l s h
    obtain ⟨n, g, _, loan⟩ := h.geometry
    exact ⟨n, g, loan⟩
  · intro l s h e found
    obtain ⟨n, g, _, _⟩ := h.geometry
    simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · simpa [atOffset] using prefixSafe g 0 4 (by decide) (by change 4 ≤ 146; decide) true
    · exact prefixSafe g 4 4 (by decide) (by change 8 ≤ 146; decide) false

end Quic.OnVN.RISCV64
