import Proofs.RISCV64ResidentWord
import Expected.QuicRangeRemoveRISCV64Trace
import Proofs.QuicRangeRemoveRISCV64Scalar
import Proofs.QuicRangeRemoveRISCV64Write

noncomputable section
namespace Quic.RangeRemove.RISCV64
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
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have staged : Live c stage := putLive c live _ _ (by simp [ScratchRegister])
  have stagedRegs : ScalarRegisters p stage := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | exact (read_put_other _ _ _ _ (by decide)).trans known.link
      | exact (read_put_other _ _ _ _ (by decide)).trans known.space
      | exact (read_put_other _ _ _ _ (by decide)).trans known.cursor
      | exact (read_put_other _ _ _ _ (by decide)).trans known.count
      | exact (read_put_other _ _ _ _ (by decide)).trans known.first
      | exact (read_put_other _ _ _ _ (by decide)).trans known.next
      | exact (read_put_other _ _ _ _ (by decide)).trans known.source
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
    (allow : pointer+delta = c.indexPtr ∨ SpaceWord c.space (pointer+delta)) :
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
  have aligned := allow.elim (fun same => same ▸ plat.indexAligned) (wordAligned c plat _)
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

theorem addr_sub32 (c : RunContext) : c.addr 50 - 32 = c.addr 18 := by
  unfold RunContext.addr
  bv_omega

theorem slotNext (space : Address) (i : Nat) :
    slotAddr space (i+1) = slotAddr space i + 16 := by
  unfold slotAddr
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem rangeWord (c : RunContext) (i : Nat) (small : i < 12) (h : Address)
    (half : h = 0 ∨ h = 8) : SpaceWord c.space (slotAddr c.space i+h) :=
  Or.inr ⟨i, h, small, half, rfl⟩

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_traced : IterationTraceExpected := by
  intro c s p i n plat before countSmall active
  have nextSmall : i+1 < 12 := by omega
  let next : Address := BitVec.ofNat 64 (i+1)
  let src := iterationSource c i
  let dst := slotAddr c.space i
  let low := wordAt c s src
  let high := wordAt c s (src+8)
  have cursorNext : p.cursor+1 = next := by
    rw [before.cursor]
    exact (BitVec.ofNat_add i 1).symm
  have shifted : next <<< (4 : Nat) = BitVec.ofNat 64 (16*(i+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [next, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  have sourceAddr : (next <<< (4 : Nat))+p.first = src := by
    rw [shifted, before.first]
    unfold src iterationSource slotAddr
    rw [BitVec.add_comm]
  have insideSrc : SpaceWord c.space src := by simpa [src, iterationSource] using rangeWord c (i+1) nextSmall 0 (Or.inl rfl)
  have insideSrcHi : SpaceWord c.space (src+8) := rangeWord c (i+1) nextSmall 8 (Or.inr rfl)
  have insideDst : SpaceWord c.space dst := by simpa [dst] using rangeWord c i (by omega) 0 (Or.inl rfl)
  have insideDstHi : SpaceWord c.space (dst+8) := rangeWord c i (by omega) 8 (Or.inr rfl)
  have adj : src = dst+16 := slotNext c.space i
  have addrLo : src + (-16 : Address) = dst := by rw [adj]; bv_omega
  have addrHi : src + (-8 : Address) = dst+8 := by rw [adj]; bv_omega
  let p1 := {p with next := next}
  let p3 := {p1 with source := next <<< (4 : Nat)}
  let p4 := {p3 with source := src}
  let q := {p4 with cursor := next}
  let s1 := advance s (c.addr 22) .x14 next
  let s2 := put (put s1 .nextPC (c.addr 26)) .PC (c.addr 26)
  let s3 := advance s2 (c.addr 30) .x15 (next <<< (4 : Nat))
  let s4 := advance s3 (c.addr 32) .x15 src
  let s5 := advance s4 (c.addr 36) .x16 low
  let s6 := advance s5 (c.addr 40) .x17 high
  let s7 := put (patchWord (put s6 .nextPC (c.addr 44)) (c.physical dst) low) .PC (c.addr 44)
  let s8 := put (patchWord (put s7 .nextPC (c.addr 48)) (c.physical (dst+8)) high) .PC (c.addr 48)
  let s9 := advance s8 (c.addr 50) .x11 next
  let t := put (put (put s9 .nextPC (c.addr 52)) .nextPC (c.addr 18)) .PC (c.addr 18)
  have noExit : ¬ p1.count.toNat ≤ p1.next.toNat := by
    simp [p1, before.count, next, Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
    omega
  have l1 : Live c s1 := advanceLive c before.live _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := pcLive c (stagedLive c l1 _) _
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have l4 : Live c s4 := advanceLive c l3 _ _ _ (by simp [ScratchRegister])
  have l5 : Live c s5 := advanceLive c l4 _ _ _ (by simp [ScratchRegister])
  have l6 : Live c s6 := advanceLive c l5 _ _ _ (by simp [ScratchRegister])
  have l7 : Live c s7 := pcLive c (wordLive c plat (stagedLive c l6 _) dst low insideDst) _
  have l8 : Live c s8 := pcLive c (wordLive c plat (stagedLive c l7 _) (dst+8) high insideDstHi) _
  have l9 : Live c s9 := advanceLive c l8 _ _ _ (by simp [ScratchRegister])
  have l10 : Live c t := pcLive c (stagedLive c (stagedLive c l9 _) _) _
  have known1 : ScalarRegisters p1 s1 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := before.regs
    constructor <;> simp [p1, s1, advance, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known2 : ScalarRegisters p1 s2 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known1
    constructor <;> simp [s2, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known3 : ScalarRegisters p3 s3 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known2
    constructor <;> simp [p3, p1, s3, advance, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known4 : ScalarRegisters p4 s4 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known3
    constructor <;> simp [p4, p3, s4, advance, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known8 : ScalarRegisters p4 s8 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known4
    constructor <;>
      simp [s8, s7, s6, s5, advance, patchWord_regs, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known9 : ScalarRegisters q s9 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known8
    constructor <;> simp [q, p4, s9, advance, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have known10 : ScalarRegisters q t := by
    obtain ⟨a,b,d,e,f,g,h⟩ := known9
    constructor <;> simp [t, put, Std.ExtDHashMap.get?_insert, a,b,d,e,f,g,h]
  have r1 : retire.run s = .ok true s1 := by
    have aligned : Sail.BitVec.access (scalarNext p (c.addr 18) 18) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 18 + 4) 0 = 0#1
      rw [show c.addr 18 + 4 = c.addr 22 from addr_add c 18 4]
      exact addr_aligned c plat 22 (by decide)
    simpa only [show (expandedAt 18).get!.1 = 4 by rfl, show c.addr 18 + 4#64 = c.addr 22 from addr_add c 18 4, s1, advance, scalarAfter, scalarNext, cursorNext,
      show c.addr 18 + 4 = c.addr 22 from addr_add c 18 4] using
      scalar_step c plat s p 18 before.live before.regs before.pc (by decide) (by decide) aligned
  have r2 : retire.run s1 = .ok true s2 := by
    have aligned : Sail.BitVec.access (scalarNext p1 (c.addr 22) 22) 0 = 0#1 := by
      simp only [scalarNext, if_neg noExit, show c.addr 22+4 = c.addr 26 from addr_add c 22 4]
      exact addr_aligned c plat 26 (by decide)
    simpa only [show (expandedAt 22).get!.1 = 4 by rfl, show c.addr 22 + 4#64 = c.addr 26 from addr_add c 22 4, s2, scalarAfter, scalarNext, if_neg noExit,
      show c.addr 22+4 = c.addr 26 from addr_add c 22 4] using
      scalar_step c plat s1 p1 22 l1 known1 (read_put _ _ _) (by decide) (by decide) aligned
  have r3 : retire.run s2 = .ok true s3 := by
    have aligned : Sail.BitVec.access (scalarNext p1 (c.addr 26) 26) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 26+4) 0 = 0#1
      rw [show c.addr 26+4 = c.addr 30 from addr_add c 26 4]
      exact addr_aligned c plat 30 (by decide)
    simpa only [show (expandedAt 26).get!.1 = 4 by rfl, show c.addr 26 + 4#64 = c.addr 30 from addr_add c 26 4, s3, advance, scalarAfter, scalarNext, p1,
      show c.addr 26+4 = c.addr 30 from addr_add c 26 4] using
      scalar_step c plat s2 p1 26 l2 known2 (read_put _ _ _) (by decide) (by decide) aligned
  have r4 : retire.run s3 = .ok true s4 := by
    have aligned : Sail.BitVec.access (scalarNext p3 (c.addr 30) 30) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 30+2) 0 = 0#1
      rw [show c.addr 30+2 = c.addr 32 from addr_add c 30 2]
      exact addr_aligned c plat 32 (by decide)
    simpa only [show (expandedAt 30).get!.1 = 2 by rfl, show c.addr 30 + 2#64 = c.addr 32 from addr_add c 30 2, s4, advance, scalarAfter, scalarNext, p3, p1, sourceAddr,
      show c.addr 30+2 = c.addr 32 from addr_add c 30 2] using
      scalar_step c plat s3 p3 30 l3 known3 (read_put _ _ _) (by decide) (by decide) aligned
  have r5 : retire.run s4 = .ok true s5 := by
    have h := read_step c plat s4 src 32 4 .x15 .x16 0 rfl rfl l4 (read_put _ _ _)
      rfl (by decide) (by decide) known4.source (by decide) (Or.inr (by simpa using insideSrc))
    have word : wordAt c s4 src = low := by
      simp only [s4, s3, s2, s1, advance, wordAt_put, low]
    simpa only [show src + (0 : Address) = src from BitVec.add_zero _, word] using h
  have r6 : retire.run s5 = .ok true s6 := by
    have reg : s5.regs.get? .x15 = some src :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans known4.source
    have h := read_step c plat s5 src 36 4 .x15 .x17 8 rfl rfl l5 (read_put _ _ _)
      rfl (by decide) (by decide) reg (by decide) (Or.inr insideSrcHi)
    have word : wordAt c s5 (src+8) = high := by
      simp only [s5, s4, s3, s2, s1, advance, wordAt_put, high]
    rw [word] at h
    exact h
  have r7 : retire.run s6 = .ok true s7 := by
    have reg : s6.regs.get? .x15 = some src :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans known4.source)
    have data : s6.regs.get? .x16 = some low :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_same _ _ _ _ (by decide))
    have h := write_step c plat s6 src low 40 4 .x15 .x16 (-16) rfl rfl l6 (read_put _ _ _)
      rfl (by decide) (by decide) reg (by decide) data (by decide) (by simpa only [addrLo] using insideDst)
    simpa only [s7, addrLo] using h
  have r8 : retire.run s7 = .ok true s8 := by
    have unchanged (r : Register) (hPC : r ≠ .PC) (hNext : r ≠ .nextPC) :
        s7.regs.get? r = s6.regs.get? r := by
      unfold s7
      rw [read_put_other _ _ _ _ hPC, patchWord_regs, read_put_other _ _ _ _ hNext]
    have reg : s7.regs.get? .x15 = some src :=
      (unchanged _ (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans known4.source))
    have data : s7.regs.get? .x17 = some high :=
      (unchanged _ (by decide) (by decide)).trans (advance_same _ _ _ _ (by decide))
    have h := write_step c plat s7 src high 44 4 .x15 .x17 (-8) rfl rfl l7 (read_put _ _ _)
      rfl (by decide) (by decide) reg (by decide) data (by decide) (by simpa only [addrHi] using insideDstHi)
    simpa only [s8, addrHi] using h
  have r9 : retire.run s8 = .ok true s9 := by
    have aligned : Sail.BitVec.access (scalarNext p4 (c.addr 48) 48) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 48+2) 0 = 0#1
      rw [show c.addr 48+2 = c.addr 50 from addr_add c 48 2]
      exact addr_aligned c plat 50 (by decide)
    simpa only [show (expandedAt 48).get!.1 = 2 by rfl, show c.addr 48 + 2#64 = c.addr 50 from addr_add c 48 2, s9, advance, scalarAfter, scalarNext, p4, p3, p1,
      show c.addr 48+2 = c.addr 50 from addr_add c 48 2] using
      scalar_step c plat s8 p4 48 l8 known8 (read_put _ _ _) (by decide) (by decide) aligned
  have r10 : retire.run s9 = .ok true t := by
    have aligned : Sail.BitVec.access (scalarNext q (c.addr 50) 50) 0 = 0#1 := by
      simp only [scalarNext, addr_sub32]
      exact addr_aligned c plat 18 (by decide)
    simpa only [show (expandedAt 50).get!.1 = 2 by rfl, show c.addr 50 + 2#64 = c.addr 52 from addr_add c 50 2, t, scalarAfter, scalarNext, addr_sub32,
      show c.addr 50+2 = c.addr 52 from addr_add c 50 2] using
      scalar_step c plat s9 q 50 l9 known9 (read_put _ _ _) (by decide) (by decide) aligned
  refine ⟨t, q, ?_, ⟨read_put _ _ _, l10, known10, before.linkAligned, before.space, rfl,
    before.count, before.first⟩, rfl, ?_⟩
  · have source5 : s5.regs.get? .x15 = some src :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans known4.source
    have source6 : s6.regs.get? .x15 = some src :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans source5
    have source7 : s7.regs.get? .x15 = some src := by
      unfold s7
      rw [read_put_other _ _ _ _ (by decide), patchWord_regs, read_put_other _ _ _ _ (by decide)]
      exact source6
    have o4 : observe c s4 32 = event c 32 (.some (.read src)) := by
      have source4 : s4.regs.get? .x15 = some src := known4.source
      simp [observe, source4]
    have o5 : observe c s5 36 = event c 36 (.some (.read (src+8))) := by simp [observe, source5]
    have o6 : observe c s6 40 = event c 40 (.some (.write dst)) := by
      have addr := addrLo
      rw [← BitVec.sub_eq_add_neg] at addr
      simp only [observe, source6, Option.map_some]
      exact congrArg (fun a => event c 40 (.some (.write a))) addr
    have o7 : observe c s7 44 = event c 44 (.some (.write (dst+8))) := by
      have addr := addrHi
      rw [← BitVec.sub_eq_add_neg] at addr
      simp only [observe, source7, Option.map_some]
      exact congrArg (fun a => event c 44 (.some (.write a))) addr
    exact trace_cons 18 _ (by decide) r1 before.pc rfl
      (trace_cons 22 _ (by decide) r2 (read_put _ _ _) rfl
      (trace_cons 26 _ (by decide) r3 (read_put _ _ _) rfl
      (trace_cons 30 _ (by decide) r4 (read_put _ _ _) rfl
      (trace_cons 32 _ (by decide) r5 (read_put _ _ _) o4
      (trace_cons 36 _ (by decide) r6 (read_put _ _ _) o5
      (trace_cons 40 _ (by decide) r7 (read_put _ _ _) o6
      (trace_cons 44 _ (by decide) r8 (read_put _ _ _) o7
      (trace_cons 48 _ (by decide) r9 (read_put _ _ _) rfl
      (trace_cons 50 _ (by decide) r10 (read_put _ _ _) rfl (Traced.nil _))))))))))
  · rfl

theorem iteration : IterationExpected := by
  intro c s p i n plat before small active
  obtain ⟨t, q, trace, after, link, mem⟩ := iteration_traced c s p i n plat before small active
  exact ⟨t, q, traced_steps trace, after, link, mem⟩

end Quic.RangeRemove.RISCV64
