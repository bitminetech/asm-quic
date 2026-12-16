import Proofs.RISCV64ResidentWord
import Expected.QuicRangeInsertRISCV64Iteration
import Proofs.QuicRangeInsertRISCV64Scalar
import Proofs.QuicRangeInsertRISCV64Write

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

abbrev Live (c : RunContext) (s : RAMMachine) := ResidentFrame c.footprint c.initial s

theorem addr_add (c : RunContext) (off width : Nat) :
    c.addr off + BitVec.ofNat 64 width = c.addr (off+width) := by
  simp [RunContext.addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem addr_aligned (c : RunContext) (plat : Platform c) (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (c.addr off) 0 = 0#1 := by
  apply align_delta c.base _ plat.baseAligned
  rw [align_lowbit]
  simpa only [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)] using even

theorem wordAligned (c : RunContext) (plat : Platform c) (a : Address) (h : SpaceWord c.space a) :
    a.toNat % 8 = 0 := by
  have space := plat.spaceAligned
  rcases h with rfl | ⟨slot, half, bound, hh, rfl⟩
  · simp only [BitVec.toNat_add, BitVec.reduceToNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega
  · rcases hh with rfl | rfl <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat,
        Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)] <;> omega

theorem putLive (c : RunContext) {s : RAMMachine} (live : Live c s)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) : Live c (put s r v) :=
  resident_trans live (resident_put _ _ _ _ scratch)

theorem wordLive (c : RunContext) (plat : Platform c) {s : RAMMachine} (live : Live c s)
    (a v : Address) (inSpace : SpaceWord c.space a) :
    Live c (patchWord s (c.physical a) v) :=
  resident_trans live (resident_patchWord _ _ _ _ (plat.separated a inSpace))

theorem wordAt_put (c : RunContext) (s : RAMMachine) (a : Address)
    (r : Register) (v : RegisterType r) : wordAt c (put s r v) a = wordAt c s a := by
  rfl

theorem patchWord_regs (s : RAMMachine) (p v : Address) :
    (patchWord s p v).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

theorem patchWord_put_mem (s : RAMMachine) (a v : Address)
    (r : Register) (w : RegisterType r) :
    (patchWord (put s r w) a v).mem = (patchWord s a v).mem := by rfl

theorem wordAt_mem_eq (c : RunContext) (s t : RAMMachine) (a : Address)
    (h : s.mem = t.mem) : wordAt c s a = wordAt c t a := by
  unfold wordAt RunContext.map
  have hm : mapping c.physical s = mapping c.physical t := by simp [mapping, h]
  rw [hm]

theorem scalar_step (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs) (off : Nat)
    (live : Live c s) (known : ScalarRegisters p s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : off ∈ scalarSites) (even : off % 2 = 0)
    (alignNext : Sail.BitVec.access (scalarNext p (c.addr off) off) 0 = 0#1) :
    let stage := put s .nextPC (c.addr off + BitVec.ofNat 64 (expandedAt off).get!.1)
    retire.run s =
      .ok true (put (scalarAfter p (c.addr off) stage off) .PC (scalarNext p (c.addr off) off)) := by
  intro stage
  have inside : off ∈ sites := by
    simp only [scalarSites, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have staged : Live c stage := putLive c live _ _ (by simp [ScratchRegister])
  have stagedRegs : ScalarRegisters p stage := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | exact (read_put_other _ _ _ _ (by decide)).trans known.link
      | exact (read_put_other _ _ _ _ (by decide)).trans known.space
      | exact (read_put_other _ _ _ _ (by decide)).trans known.index
      | exact (read_put_other _ _ _ _ (by decide)).trans known.count
      | exact (read_put_other _ _ _ _ (by decide)).trans known.first
      | exact (read_put_other _ _ _ _ (by decide)).trans known.cursor
      | exact (read_put_other _ _ _ _ (by decide)).trans known.address
  exact scalar (c.map s) s p (c.addr off) off site atPC (addr_aligned c plat off even)
    (zca_of_frame live.protectedFrame plat.misa)
    (landing_disabled_of_frame live.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege)
    (plat.fetch s off live inside) stagedRegs (zca_of_frame staged.protectedFrame plat.misa)
    (landing_disabled_of_frame staged.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege) alignNext

theorem read_step (c : RunContext) (plat : Platform c) (s : RAMMachine) (pointer : Address)
    (off width : Nat) (src dst : Register) (delta : Address)
    (srcType : RegisterType src = Address) (dstType : RegisterType dst = Address)
    (live : Live c s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : readSite off = some (width, src, dst, delta)) (inside : off ∈ sites) (even : off % 2 = 0)
    (reg : s.regs.get? src = some (cast srcType.symm pointer)) (notNext : src ≠ .nextPC)
    (allow : pointer+delta = c.indexPtr ∨ pointer+delta = c.pnPtr ∨ SpaceWord c.space (pointer+delta)) :
    retire.run s = .ok true
      (put (put (put s .nextPC (c.addr (off+width))) dst
        (cast dstType.symm (wordAt c s (pointer+delta)))) .PC (c.addr (off+width))) := by
  let staged := put s .nextPC (c.addr off+BitVec.ofNat 64 width)
  have ls : Live c staged := putLive c live _ _ (by simp [ScratchRegister])
  obtain ⟨status, atStatus, mp⟩ := plat.status
  obtain ⟨mode, tm⟩ := plat.translation staged ls
  have flags : ∃ status mode, staged.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      staged.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run staged = .ok mode staged := ⟨status, mode, (ls.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus,
    mp, (ls.1 .cur_privilege (by simp [ScratchRegister])).symm.trans plat.privilege, tm⟩
  have access := plat.read staged (pointer+delta) ls allow
  have aligned : (pointer+delta).toNat % 8 = 0 := by
    rcases allow with h | h | h
    · rw [h]; exact plat.indexAligned
    · rw [h]; exact plat.pnAligned
    · exact wordAligned c plat _ h
  have fetched : InitialFetchGranules (c.map staged) s (c.addr off) (halfword off) (halfword (off+2)) :=
    plat.fetch s off live inside
  have effect := read (c.map staged) s (c.addr off) pointer off width src dst delta srcType dstType
    site atPC (addr_aligned c plat off even) (zca_of_frame live.protectedFrame plat.misa)
    (landing_disabled_of_frame live.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege) fetched
    ((read_put_other _ _ _ _ notNext).trans reg) access.1 flags access.2 aligned
  simpa only [← addr_add, wordAt_put, staged, wordAt] using effect

theorem write_step (c : RunContext) (plat : Platform c) (s : RAMMachine) (pointer value : Address)
    (off width : Nat) (base src : Register) (delta : Address)
    (baseType : RegisterType base = Address) (srcType : RegisterType src = Address)
    (live : Live c s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : writeSite off = some (width, base, src, delta)) (inside : off ∈ sites) (even : off % 2 = 0)
    (ptr : s.regs.get? base = some (cast baseType.symm pointer)) (baseNext : base ≠ .nextPC)
    (data : s.regs.get? src = some (cast srcType.symm value)) (srcNext : src ≠ .nextPC)
    (allow : SpaceWord c.space (pointer+delta)) :
    retire.run s = .ok true (put (patchWord (put s .nextPC (c.addr (off+width)))
      (c.physical (pointer+delta)) value) .PC (c.addr (off+width))) := by
  let staged := put s .nextPC (c.addr off+BitVec.ofNat 64 width)
  have ls : Live c staged := putLive c live _ _ (by simp [ScratchRegister])
  have effect := write (c.map s) s (c.addr off) pointer (c.physical (pointer+delta)) value
    off width base src delta baseType srcType site atPC (addr_aligned c plat off even)
    (zca_of_frame live.protectedFrame plat.misa)
    (landing_disabled_of_frame live.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege)
    (plat.fetch s off live inside) ((read_put_other _ _ _ _ baseNext).trans ptr)
    ((read_put_other _ _ _ _ srcNext).trans data) (plat.write staged (pointer+delta) ls allow)
    (wordAligned c plat _ allow)
  simpa only [← addr_add, staged] using effect

theorem stagedLive (c : RunContext) {s : RAMMachine} (live : Live c s) (pc : Address) :
    Live c (put s .nextPC pc) := putLive c live _ _ (by simp [ScratchRegister])

theorem pcLive (c : RunContext) {s : RAMMachine} (live : Live c s) (pc : Address) :
    Live c (put s .PC pc) := putLive c live _ _ (by simp [ScratchRegister])

def advance (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

theorem advanceLive (c : RunContext) {s : RAMMachine} (live : Live c s) (pc : Address)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) :
    Live c (advance s pc r v) :=
  pcLive c (putLive c (stagedLive c live pc) r v scratch) pc

theorem advance_same (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (otherPC : r ≠ .PC) : (advance s pc r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ otherPC).trans (read_put _ _ _)

theorem advance_other (s : RAMMachine) (pc : Address) (r q : Register) (v : RegisterType r)
    (otherPC : q ≠ .PC) (otherNext : q ≠ .nextPC) (otherQ : q ≠ r) :
    (advance s pc r v).regs.get? q = s.regs.get? q :=
  (read_put_other _ _ _ _ otherPC).trans ((read_put_other _ _ _ _ otherQ).trans (read_put_other _ _ _ _ otherNext))

theorem retireSteps_succ {s t : RAMMachine} (rest : Nat) (step : retire.run s = .ok true t) :
    (retireSteps (rest+1)).run s = (retireSteps rest).run t := by
  simp [retireSteps, step]

theorem traced_steps {c : RunContext} {es : List Event} {s t : RAMMachine}
    (trace : Traced c es s t) : (retireSteps es.length).run s = .ok true t := by
  induction trace with
  | nil => rfl
  | next _ _ _ retired _ ih =>
    rw [List.length_cons, retireSteps_succ _ retired]
    exact ih

theorem trace_cons {c : RunContext} {s t u : RAMMachine} {es : List Event} (off : Nat)
    (event : Event) (site : off ∈ sites) (retired : retire.run s = .ok true t)
    (pc : s.regs.get? .PC = some (c.addr off)) (observed : observe c s off = event)
    (tail : Traced c es t u) : Traced c (event::es) s u :=
  Traced.next site pc observed retired tail

theorem trace_append {c : RunContext} {es fs : List Event} {s t u : RAMMachine}
    (first : Traced c es s t) (second : Traced c fs t u) : Traced c (es++fs) s u := by
  induction first with
  | nil => exact second
  | next site pc observed retired _ ih =>
    exact Traced.next site pc observed retired (ih second)

theorem slotNext (space : Address) (i : Nat) :
    slotAddr space (i+1) = slotAddr space i + 16 := by
  unfold slotAddr
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem rangeWord (c : RunContext) (i : Nat) (small : i < 12) (h : Address)
    (half : h = 0 ∨ h = 8) : SpaceWord c.space (slotAddr c.space i+h) :=
  Or.inr ⟨i, h, small, half, rfl⟩

theorem scalarAt (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off width next : Nat) (live : Live c s) (known : ScalarRegisters p s)
    (atPC : s.regs.get? .PC = some (c.addr off))
    (site : off ∈ scalarSites) (even : off % 2 = 0) (nextEven : next % 2 = 0)
    (len : (expandedAt off).get!.1 = width)
    (nextAddr : scalarNext p (c.addr off) off = c.addr next) :
    retire.run s = .ok true (put (scalarAfter p (c.addr off)
      (put s .nextPC (c.addr (off+width))) off) .PC (c.addr next)) := by
  have aligned : Sail.BitVec.access (scalarNext p (c.addr off) off) 0 = 0#1 := by
    rw [nextAddr]
    exact addr_aligned c plat _ nextEven
  simpa only [nextAddr, len, addr_add] using scalar_step c plat s p off live known atPC site even aligned

theorem shiftedIndex (i : Address) : i <<< (4 : Nat) = BitVec.ofNat 64 (16 * BitVec.toNat i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

set_option maxHeartbeats 2200000 in
set_option linter.unusedSimpArgs false in
theorem iteration : IterationExpected := by
  intro c s p cursor plat before cap active
  let dst := slotAddr c.space cursor
  let lo := wordAt c s (dst-16)
  let hi := wordAt c s (dst-8)
  have pos : 0 < cursor := by omega
  have cursorNat : p.cursor.toNat = cursor := by
    rw [before.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have noExit : ¬ p.cursor.toNat ≤ p.index.toNat := by rw [cursorNat]; omega
  have shiftEq : (p.cursor <<< (4 : Nat)) + p.first = dst := by
    rw [shiftedIndex, cursorNat, before.first]
    exact BitVec.add_comm _ _
  have decEq : p.cursor - 1 = BitVec.ofNat 64 (cursor-1) := by
    rw [before.cursor, ← show cursor - 1 + 1 = cursor by omega, BitVec.ofNat_add]
    bv_omega
  have adj : dst = slotAddr c.space (cursor-1) + 16 := by
    rw [← slotNext, show cursor-1+1 = cursor by omega]
  have loSrc : SpaceWord c.space (dst-16) := by
    rw [show dst-16 = slotAddr c.space (cursor-1) + 0 by rw [adj]; bv_omega]
    exact rangeWord c _ (by omega) 0 (.inl rfl)
  have hiSrc : SpaceWord c.space (dst-8) := by
    rw [show dst-8 = slotAddr c.space (cursor-1) + 8 by rw [adj]; bv_omega]
    exact rangeWord c _ (by omega) 8 (.inr rfl)
  have loDst : SpaceWord c.space dst := by simpa [dst] using rangeWord c cursor cap 0 (.inl rfl)
  have hiDst : SpaceWord c.space (dst+8) := rangeWord c cursor cap 8 (.inr rfl)
  let s₁ := put (put s .nextPC (c.addr 36)) .PC (c.addr 36)
  let s₂ := advance s₁ (c.addr 40) .x16 (p.cursor <<< (4 : Nat))
  let s₃ := advance s₂ (c.addr 42) .x16 dst
  let s₄ := advance s₃ (c.addr 46) .x17 lo
  let s₅ := advance s₄ (c.addr 50) .x5 hi
  let s₆ := put (patchWord (put s₅ .nextPC (c.addr 54)) (c.physical dst) lo) .PC (c.addr 54)
  let s₇ := put (patchWord (put s₆ .nextPC (c.addr 58)) (c.physical (dst+8)) hi) .PC (c.addr 58)
  let s₈ := advance s₇ (c.addr 60) .x15 (p.cursor-1)
  let t := put (put (put s₈ .nextPC (c.addr 62)) .nextPC (c.addr 32)) .PC (c.addr 32)
  let p₂ := {p with address := p.cursor <<< (4 : Nat)}
  let p₃ := {p with address := dst}
  let q := {p₃ with cursor := p.cursor-1}
  have l₁ : Live c s₁ := pcLive c (stagedLive c before.live _) _
  have l₂ : Live c s₂ := advanceLive c l₁ _ _ _ (by simp [ScratchRegister])
  have l₃ : Live c s₃ := advanceLive c l₂ _ _ _ (by simp [ScratchRegister])
  have l₄ : Live c s₄ := advanceLive c l₃ _ _ _ (by simp [ScratchRegister])
  have l₅ : Live c s₅ := advanceLive c l₄ _ _ _ (by simp [ScratchRegister])
  have l₆ : Live c s₆ := pcLive c (wordLive c plat (stagedLive c l₅ _) dst lo loDst) _
  have l₇ : Live c s₇ := pcLive c (wordLive c plat (stagedLive c l₆ _) (dst+8) hi hiDst) _
  have l₈ : Live c s₈ := advanceLive c l₇ _ _ _ (by simp [ScratchRegister])
  have liveT : Live c t := pcLive c (stagedLive c (stagedLive c l₈ _) _) _
  obtain ⟨lk, spc, idx, cnt, fst, cur, ptr⟩ := before.regs
  have k₁ : ScalarRegisters p s₁ := by
    constructor <;> simp [s₁, put, Std.ExtDHashMap.get?_insert, lk, spc, idx, cnt, fst, cur, ptr]
  have k₂ : ScalarRegisters p₂ s₂ := by
    constructor <;> simp [p₂, s₂, s₁, advance, put, Std.ExtDHashMap.get?_insert, lk, spc, idx, cnt, fst, cur, ptr]
  have k₃ : ScalarRegisters p₃ s₃ := by
    constructor <;> simp [p₃, s₃, s₂, s₁, advance, put, Std.ExtDHashMap.get?_insert, lk, spc, idx, cnt, fst, cur, ptr]
  have k₇ : ScalarRegisters p₃ s₇ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₃
    constructor <;> simp [s₇,s₆,s₅,s₄, advance, patchWord_regs, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have k₈ : ScalarRegisters q s₈ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₇
    constructor <;> simp [q, p₃, s₈, advance, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have kT : ScalarRegisters q t := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₈
    constructor <;> simp [t, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have r₁ : retire.run s = .ok true s₁ := by
    have jump : scalarNext p (c.addr 32) 32 = c.addr 36 := by
      simp only [scalarNext, if_neg noExit]
      exact addr_add c 32 4
    simpa only [scalarAfter, if_neg noExit, s₁] using
      scalarAt c plat s p 32 4 36 before.live before.regs before.pc (by decide) (by decide) (by decide) rfl jump
  have r₂ : retire.run s₁ = .ok true s₂ :=
    scalarAt c plat s₁ p 36 4 40 l₁ k₁ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 36 4)
  have r₃ : retire.run s₂ = .ok true s₃ := by
    simpa only [scalarAfter, p₂, shiftEq, s₃, advance] using
      scalarAt c plat s₂ p₂ 40 2 42 l₂ k₂ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 40 2)
  have ptr₄ : s₄.regs.get? .x16 = some dst :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans k₃.address
  have ptr₅ : s₅.regs.get? .x16 = some dst :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr₄
  have ptr₆ : s₆.regs.get? .x16 = some dst := by
    unfold s₆
    rw [read_put_other _ _ _ _ (by decide), patchWord_regs, read_put_other _ _ _ _ (by decide)]
    exact ptr₅
  have r₄ : retire.run s₃ = .ok true s₄ := by
    have h := read_step c plat s₃ dst 42 4 .x16 .x17 (-16) rfl rfl l₃ (read_put _ _ _)
      rfl (by decide) (by decide) k₃.address (by decide) (.inr (.inr (by simpa [BitVec.sub_eq_add_neg] using loSrc)))
    simpa only [← BitVec.sub_eq_add_neg, wordAt_put, s₄, advance, lo, s₃, s₂, s₁] using h
  have r₅ : retire.run s₄ = .ok true s₅ := by
    have h := read_step c plat s₄ dst 46 4 .x16 .x5 (-8) rfl rfl l₄ (read_put _ _ _)
      rfl (by decide) (by decide) ptr₄ (by decide) (.inr (.inr (by simpa [BitVec.sub_eq_add_neg] using hiSrc)))
    simpa only [← BitVec.sub_eq_add_neg, wordAt_put, s₅, advance, hi, s₄, s₃, s₂, s₁] using h
  have lowReg : s₅.regs.get? .x17 = some lo :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_same _ _ _ _ (by decide))
  have highReg : s₆.regs.get? .x5 = some hi := by
    unfold s₆
    rw [read_put_other _ _ _ _ (by decide), patchWord_regs, read_put_other _ _ _ _ (by decide)]
    exact advance_same _ _ _ _ (by decide)
  have r₆ : retire.run s₅ = .ok true s₆ := by
    have h := write_step c plat s₅ dst lo 50 4 .x16 .x17 0 rfl rfl l₅ (read_put _ _ _)
      rfl (by decide) (by decide) ptr₅ (by decide) lowReg (by decide) (by simpa using loDst)
    rw [show dst + (0 : Address) = dst from BitVec.add_zero _] at h
    exact h
  have r₇ : retire.run s₆ = .ok true s₇ :=
    write_step c plat s₆ dst hi 54 4 .x16 .x5 8 rfl rfl l₆ (read_put _ _ _)
      rfl (by decide) (by decide) ptr₆ (by decide) highReg (by decide) hiDst
  have r₈ : retire.run s₇ = .ok true s₈ :=
    scalarAt c plat s₇ p₃ 58 2 60 l₇ k₇ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 58 2)
  have back : c.addr 60 - 28 = c.addr 32 := by unfold RunContext.addr; bv_omega
  have r₉ : retire.run s₈ = .ok true t := by
    simpa only [scalarAfter, back, t] using
      scalarAt c plat s₈ q 60 2 32 l₈ k₈ (read_put _ _ _) (by decide) (by decide) (by decide) rfl back
  refine ⟨t, q, ?_, ⟨read_put _ _ _, liveT, kT, before.linkAligned, before.space, decEq,
    before.first⟩, rfl, rfl, rfl, ?_, rfl⟩
  · refine trace_cons 32 _ (by decide) r₁ before.pc rfl ?_
    refine trace_cons 36 _ (by decide) r₂ (read_put _ _ _) rfl ?_
    refine trace_cons 40 _ (by decide) r₃ (read_put _ _ _) rfl ?_
    refine trace_cons 42 _ (by decide) r₄ (read_put _ _ _) ?_ ?_
    · simp [observe, k₃.address, p₃, dst]
    refine trace_cons 46 _ (by decide) r₅ (read_put _ _ _) ?_ ?_
    · simp [observe, ptr₄, dst]
    refine trace_cons 50 _ (by decide) r₆ (read_put _ _ _) ?_ ?_
    · simp [observe, ptr₅, dst]
    refine trace_cons 54 _ (by decide) r₇ (read_put _ _ _) ?_ ?_
    · simp [observe, ptr₆, dst]
    refine trace_cons 58 _ (by decide) r₈ (read_put _ _ _) rfl ?_
    exact trace_cons 60 _ (by decide) r₉ (read_put _ _ _) rfl (.nil _)
  · simp [t,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁, advance, patchWord_regs, put, Std.ExtDHashMap.get?_insert]

end Quic.RangeInsert.RISCV64
