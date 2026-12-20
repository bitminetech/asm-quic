import Proofs.RISCV64ResidentWord
import Expected.QuicRangesRemoveRISCV64Trace
import Proofs.QuicRangesRemoveRISCV64Scalar
import Proofs.QuicRangesRemoveRISCV64Write

noncomputable section
namespace Quic.RangesRemove.RISCV64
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

theorem wordAligned (c : RunContext) (plat : Platform c) (a : Address) (h : SpaceWord (capacity c).toNat c.space a) :
    a.toNat % 8 = 0 := by
  have space := plat.spaceAligned
  obtain ⟨slot, half, bound, hh, rfl⟩ := h
  rcases hh with rfl | rfl <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)] <;> omega

theorem putLive (c : RunContext) {s : RAMMachine} (live : Live c s)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) : Live c (put s r v) :=
  resident_trans live (resident_put _ _ _ _ scratch)

theorem wordLive (c : RunContext) (plat : Platform c) {s : RAMMachine} (live : Live c s)
    (a v : Address) (inSpace : SpaceWord (capacity c).toNat c.space a) :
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

theorem scalar_partial (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs) (off : Nat)
    (live : Live c s) (known : ScalarReads off p s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : off ∈ scalarSites) (even : off % 2 = 0)
    (alignNext : Sail.BitVec.access (scalarNext p (c.addr off) off) 0 = 0#1) :
    let stage := put s .nextPC (c.addr off + BitVec.ofNat 64 (expandedAt off).get!.1)
    retire.run s =
      .ok true (put (scalarAfter p (c.addr off) stage off) .PC (scalarNext p (c.addr off) off)) := by
  intro stage
  have inside : off ∈ sites := by
    simp only [scalarSites, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have staged : Live c stage := putLive c live _ _ (by simp [ScratchRegister])
  have stagedRegs : ScalarReads off p stage := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | exact (read_put_other _ _ _ _ (by decide)).trans known.link
      | exact (read_put_other _ _ _ _ (by decide)).trans known.space
      | exact (read_put_other _ _ _ _ (by decide)).trans known.cap
      | exact (read_put_other _ _ _ _ (by decide)).trans known.cursor
      | exact (read_put_other _ _ _ _ (by decide)).trans known.count
      | exact fun useAt => (read_put_other _ _ _ _ (by decide)).trans (known.first useAt)
      | exact fun useAt => (read_put_other _ _ _ _ (by decide)).trans (known.next useAt)
      | exact fun useAt => (read_put_other _ _ _ _ (by decide)).trans (known.source useAt)
  exact scalar_reads (c.map s) s p (c.addr off) off site atPC (addr_aligned c plat off even)
    (zca_of_frame live.protectedFrame plat.misa)
    (landing_disabled_of_frame live.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege)
    (plat.fetch s off live inside) stagedRegs (zca_of_frame staged.protectedFrame plat.misa)
    (landing_disabled_of_frame staged.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege) alignNext

theorem scalar_step (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs) (off : Nat)
    (live : Live c s) (known : ScalarRegisters p s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : off ∈ scalarSites) (even : off % 2 = 0)
    (alignNext : Sail.BitVec.access (scalarNext p (c.addr off) off) 0 = 0#1) :
    let stage := put s .nextPC (c.addr off + BitVec.ofNat 64 (expandedAt off).get!.1)
    retire.run s =
      .ok true (put (scalarAfter p (c.addr off) stage off) .PC (scalarNext p (c.addr off) off)) := by
  exact scalar_partial c plat s p off live (known.reads off) atPC site even alignNext

theorem read_step (c : RunContext) (plat : Platform c) (s : RAMMachine) (pointer : Address)
    (off width : Nat) (src dst : Register) (delta : Address)
    (srcType : RegisterType src = Address) (dstType : RegisterType dst = Address)
    (live : Live c s) (atPC : s.regs.get? .PC = some (c.addr off))
    (site : readSite off = some (width, src, dst, delta)) (inside : off ∈ sites) (even : off % 2 = 0)
    (reg : s.regs.get? src = some (cast srcType.symm pointer)) (notNext : src ≠ .nextPC)
    (allow : (pointer+delta = c.indexPtr ∨ pointer+delta = c.indexPtr+8) ∨ SpaceWord (capacity c).toNat c.space (pointer+delta)) :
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
    rcases allow with (same | same) | inside
    · rw [same]; exact plat.indexAligned
    · rw [same, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
      simp only [BitVec.reduceToNat]
      have h := plat.indexAligned
      omega
    · exact wordAligned c plat _ inside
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
    (allow : SpaceWord (capacity c).toNat c.space (pointer+delta)) :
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

theorem addr_sub32 (c : RunContext) : c.addr 52 - 32 = c.addr 20 := by
  unfold RunContext.addr
  bv_omega

theorem slotNext (space : Address) (i : Nat) :
    slotAddr space (i+1) = slotAddr space i + 16 := by
  unfold slotAddr
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem rangeWord (c : RunContext) (i : Nat) (small : i < (capacity c).toNat) (h : Address)
    (half : h = 0 ∨ h = 8) : SpaceWord (capacity c).toNat c.space (slotAddr c.space i+h) :=
  ⟨i, h, small, half, rfl⟩

/-- At the top of the loop x16 and x17 may be absent. Each is assigned
    before its first use in an iteration. -/
structure LoopRegs (p : ScalarInputs) (s : RAMMachine) : Prop where
  link : s.regs.get? .x1 = some p.link
  space : s.regs.get? .x10 = some p.space
  cap : s.regs.get? .x13 = some p.cap
  cursor : s.regs.get? .x12 = some p.cursor
  count : s.regs.get? .x14 = some p.count
  first : s.regs.get? .x15 = some p.first

structure NextRegs (p : ScalarInputs) (s : RAMMachine) : Prop where
  link : s.regs.get? .x1 = some p.link
  space : s.regs.get? .x10 = some p.space
  cap : s.regs.get? .x13 = some p.cap
  cursor : s.regs.get? .x12 = some p.cursor
  count : s.regs.get? .x14 = some p.count
  first : s.regs.get? .x15 = some p.first
  next : s.regs.get? .x16 = some p.next

structure LoopReady (c : RunContext) (p : ScalarInputs) (s : RAMMachine) (i n : Nat) : Prop where
  pc : s.regs.get? .PC = some (c.addr 20)
  live : ResidentFrame c.footprint c.initial s
  regs : LoopRegs p s
  linkAligned : Sail.BitVec.access p.link 0 = 0#1
  space : p.space = c.space
  cursor : p.cursor = BitVec.ofNat 64 i
  count : p.count = BitVec.ofNat 64 n
  first : p.first = c.space+8

theorem LoopHead.ready {c : RunContext} {p : ScalarInputs} {s : RAMMachine} {i n : Nat}
    (h : LoopHead c p s i n) : LoopReady c p s i n :=
  ⟨h.pc,h.live,⟨h.regs.link,h.regs.space,h.regs.cap,h.regs.cursor,h.regs.count,h.regs.first⟩,
    h.linkAligned,h.space,h.cursor,h.count,h.first⟩

theorem LoopRegs.at20 {p : ScalarInputs} {s : RAMMachine} (h : LoopRegs p s) :
    ScalarReads 20 p s :=
  ⟨h.link,h.space,h.cap,h.cursor,h.count,fun _ => h.first,
    fun bad => False.elim (by simp at bad),fun bad => False.elim (by contradiction)⟩

theorem NextRegs.reads {p : ScalarInputs} {s : RAMMachine} (h : NextRegs p s)
    {off : Nat} (other : off ≠ 32) : ScalarReads off p s :=
  ⟨h.link,h.space,h.cap,h.cursor,h.count,fun _ => h.first,fun _ => h.next,fun bad => (other bad).elim⟩

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_ready :
  ∀ c s p i n, Platform c → LoopReady c p s i n → n ≤ (capacity c).toNat → i+1 < n →
    ∃ t q, Traced c (iterationTrace c i) s t ∧ LoopHead c q t (i+1) n ∧
      q.link = p.link ∧ t.mem = (copyState c s i).mem := by
  intro c s p i n plat before countSmall active
  have capBound : (capacity c).toNat ≤ 6 := by
    rcases plat.capacitySupported with h | h <;> omega
  have nextSmall : i+1 < (capacity c).toNat := by omega
  let next : Address := BitVec.ofNat 64 (i+1)
  let src := iterationSource c i
  let dst := slotAddr c.space i
  let low := wordAt c s src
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
  have insideSrc : SpaceWord (capacity c).toNat c.space src := by simpa [src, iterationSource] using rangeWord c (i+1) nextSmall 0 (Or.inl rfl)
  have insideSrcHi : SpaceWord (capacity c).toNat c.space (src+8) := rangeWord c (i+1) nextSmall 8 (Or.inr rfl)
  have insideDst : SpaceWord (capacity c).toNat c.space dst := by simpa [dst] using rangeWord c i (by omega) 0 (Or.inl rfl)
  have insideDstHi : SpaceWord (capacity c).toNat c.space (dst+8) := rangeWord c i (by omega) 8 (Or.inr rfl)
  have adj : src = dst+16 := slotNext c.space i
  have addrLo : src + (-16 : Address) = dst := by rw [adj]; bv_omega
  have addrHi : src + (-8 : Address) = dst+8 := by rw [adj]; bv_omega
  let p1 := {p with next := next}
  let p3 := {p1 with source := next <<< (4 : Nat)}
  let p4 := {p3 with source := src}
  let s1 := advance s (c.addr 24) .x16 next
  let s2 := put (put s1 .nextPC (c.addr 28)) .PC (c.addr 28)
  let s3 := advance s2 (c.addr 32) .x17 (next <<< (4 : Nat))
  let s4 := advance s3 (c.addr 34) .x17 src
  let s5 := advance s4 (c.addr 38) .x13 low
  let s6 := put (patchWord (put s5 .nextPC (c.addr 42)) (c.physical dst) low) .PC (c.addr 42)
  let high := wordAt c s6 (src+8)
  let s7 := advance s6 (c.addr 46) .x13 high
  let s8 := put (patchWord (put s7 .nextPC (c.addr 50)) (c.physical (dst+8)) high) .PC (c.addr 50)
  let p8 := {p4 with cap := high}
  let q := {p8 with cursor := next}
  let s9 := advance s8 (c.addr 52) .x12 next
  let t := put (put (put s9 .nextPC (c.addr 54)) .nextPC (c.addr 20)) .PC (c.addr 20)
  have noExit : ¬ p1.count.toNat ≤ p1.next.toNat := by
    simp [p1, before.count, next, Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
    omega
  have l1 : Live c s1 := advanceLive c before.live _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := pcLive c (stagedLive c l1 _) _
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have l4 : Live c s4 := advanceLive c l3 _ _ _ (by simp [ScratchRegister])
  have l5 : Live c s5 := advanceLive c l4 _ _ _ (by simp [ScratchRegister])
  have l6 : Live c s6 := pcLive c (wordLive c plat (stagedLive c l5 _) dst low insideDst) _
  have l7 : Live c s7 := advanceLive c l6 _ _ _ (by simp [ScratchRegister])
  have l8 : Live c s8 := pcLive c (wordLive c plat (stagedLive c l7 _) (dst+8) high insideDstHi) _
  have l9 : Live c s9 := advanceLive c l8 _ _ _ (by simp [ScratchRegister])
  have l10 : Live c t := pcLive c (stagedLive c (stagedLive c l9 _) _) _
  have known1 : NextRegs p1 s1 := by
    obtain ⟨a,b,z,d,e,f⟩ := before.regs
    constructor <;> simp [p1, s1, advance, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f]
  have known2 : NextRegs p1 s2 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := known1
    constructor <;> simp [s2, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g]
  have known3 : ScalarRegisters p3 s3 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := known2
    constructor <;> simp [p3, p1, s3, advance, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g]
  have known4 : ScalarRegisters p4 s4 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := known3
    constructor <;> simp [p4, p3, s4, advance, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g,h]
  have known8 : ScalarRegisters p8 s8 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := known4
    constructor <;>
      simp [p8, s8, s7, s6, s5, advance, patchWord_regs, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g,h]
  have known9 : ScalarRegisters q s9 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := known8
    constructor <;> simp [q, p8, s9, advance, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g,h]
  have known10 : ScalarRegisters q t := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := known9
    constructor <;> simp [t, put, Std.ExtDHashMap.get?_insert, a,b,z,d,e,f,g,h]
  have r1 : retire.run s = .ok true s1 := by
    have aligned : Sail.BitVec.access (scalarNext p (c.addr 20) 20) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 20 + 4) 0 = 0#1
      rw [show c.addr 20 + 4 = c.addr 24 from addr_add c 20 4]
      exact addr_aligned c plat 24 (by decide)
    simpa only [show (expandedAt 20).get!.1 = 4 by rfl, show c.addr 20 + 4#64 = c.addr 24 from addr_add c 20 4, s1, advance, scalarAfter, scalarNext, cursorNext,
      show c.addr 20 + 4 = c.addr 24 from addr_add c 20 4] using
      scalar_partial c plat s p 20 before.live before.regs.at20 before.pc (by decide) (by decide) aligned
  have r2 : retire.run s1 = .ok true s2 := by
    have aligned : Sail.BitVec.access (scalarNext p1 (c.addr 24) 24) 0 = 0#1 := by
      simp only [scalarNext, if_neg noExit, show c.addr 24+4 = c.addr 28 from addr_add c 24 4]
      exact addr_aligned c plat 28 (by decide)
    simpa only [show (expandedAt 24).get!.1 = 4 by rfl, show c.addr 24 + 4#64 = c.addr 28 from addr_add c 24 4, s2, scalarAfter, scalarNext, if_neg noExit,
      show c.addr 24+4 = c.addr 28 from addr_add c 24 4] using
      scalar_partial c plat s1 p1 24 l1 (known1.reads (by decide)) (read_put _ _ _) (by decide) (by decide) aligned
  have r3 : retire.run s2 = .ok true s3 := by
    have aligned : Sail.BitVec.access (scalarNext p1 (c.addr 28) 28) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 28+4) 0 = 0#1
      rw [show c.addr 28+4 = c.addr 32 from addr_add c 28 4]
      exact addr_aligned c plat 32 (by decide)
    simpa only [show (expandedAt 28).get!.1 = 4 by rfl, show c.addr 28 + 4#64 = c.addr 32 from addr_add c 28 4, s3, advance, scalarAfter, scalarNext, p1,
      show c.addr 28+4 = c.addr 32 from addr_add c 28 4] using
      scalar_partial c plat s2 p1 28 l2 (known2.reads (by decide)) (read_put _ _ _) (by decide) (by decide) aligned
  have r4 : retire.run s3 = .ok true s4 := by
    have aligned : Sail.BitVec.access (scalarNext p3 (c.addr 32) 32) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 32+2) 0 = 0#1
      rw [show c.addr 32+2 = c.addr 34 from addr_add c 32 2]
      exact addr_aligned c plat 34 (by decide)
    simpa only [show (expandedAt 32).get!.1 = 2 by rfl, show c.addr 32 + 2#64 = c.addr 34 from addr_add c 32 2, s4, advance, scalarAfter, scalarNext, p3, p1, sourceAddr,
      show c.addr 32+2 = c.addr 34 from addr_add c 32 2] using
      scalar_step c plat s3 p3 32 l3 known3 (read_put _ _ _) (by decide) (by decide) aligned
  have r5 : retire.run s4 = .ok true s5 := by
    have h := read_step c plat s4 src 34 4 .x17 .x13 0 rfl rfl l4 (read_put _ _ _)
      rfl (by decide) (by decide) known4.source (by decide) (Or.inr (by simpa using insideSrc))
    have word : wordAt c s4 src = low := by
      simp only [s4, s3, s2, s1, advance, wordAt_put, low]
    simpa only [show src + (0 : Address) = src from BitVec.add_zero _, word] using h
  have source5 : s5.regs.get? .x17 = some src :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans known4.source
  have source6 : s6.regs.get? .x17 = some src := by
    unfold s6
    rw [read_put_other _ _ _ _ (by decide), patchWord_regs, read_put_other _ _ _ _ (by decide)]
    exact source5
  have source7 : s7.regs.get? .x17 = some src :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans source6
  have r6 : retire.run s5 = .ok true s6 := by
    have data : s5.regs.get? .x13 = some low := advance_same _ _ _ _ (by decide)
    have h := write_step c plat s5 src low 38 4 .x17 .x13 (-16) rfl rfl l5 (read_put _ _ _)
      rfl (by decide) (by decide) source5 (by decide) data (by decide) (by simpa only [addrLo] using insideDst)
    simpa only [s6, addrLo] using h
  have r7 : retire.run s6 = .ok true s7 := by
    exact read_step c plat s6 src 42 4 .x17 .x13 8 rfl rfl l6 (read_put _ _ _)
      rfl (by decide) (by decide) source6 (by decide) (Or.inr insideSrcHi)
  have r8 : retire.run s7 = .ok true s8 := by
    have data : s7.regs.get? .x13 = some high := advance_same _ _ _ _ (by decide)
    have h := write_step c plat s7 src high 46 4 .x17 .x13 (-8) rfl rfl l7 (read_put _ _ _)
      rfl (by decide) (by decide) source7 (by decide) data (by decide) (by simpa only [addrHi] using insideDstHi)
    simpa only [s8, addrHi] using h
  have r9 : retire.run s8 = .ok true s9 := by
    have aligned : Sail.BitVec.access (scalarNext p8 (c.addr 50) 50) 0 = 0#1 := by
      change Sail.BitVec.access (c.addr 50+2) 0 = 0#1
      rw [show c.addr 50+2 = c.addr 52 from addr_add c 50 2]
      exact addr_aligned c plat 52 (by decide)
    simpa only [show (expandedAt 50).get!.1 = 2 by rfl, show c.addr 50 + 2#64 = c.addr 52 from addr_add c 50 2, s9, advance, scalarAfter, scalarNext, p8, p4, p3, p1,
      show c.addr 50+2 = c.addr 52 from addr_add c 50 2] using
      scalar_step c plat s8 p8 50 l8 known8 (read_put _ _ _) (by decide) (by decide) aligned
  have r10 : retire.run s9 = .ok true t := by
    have aligned : Sail.BitVec.access (scalarNext q (c.addr 52) 52) 0 = 0#1 := by
      simp only [scalarNext, addr_sub32]
      exact addr_aligned c plat 20 (by decide)
    simpa only [show (expandedAt 52).get!.1 = 2 by rfl, show c.addr 52 + 2#64 = c.addr 54 from addr_add c 52 2, t, scalarAfter, scalarNext, addr_sub32,
      show c.addr 52+2 = c.addr 54 from addr_add c 52 2] using
      scalar_step c plat s9 q 52 l9 known9 (read_put _ _ _) (by decide) (by decide) aligned
  refine ⟨t, q, ?_, ⟨read_put _ _ _, l10, known10, before.linkAligned, before.space, rfl,
    before.count, before.first⟩, rfl, ?_⟩
  · have o4 : observe c s4 34 = event c 34 (.some (.read src 8)) := by
      have source4 : s4.regs.get? .x17 = some src := known4.source
      simp [observe, source4]
    have o5 : observe c s5 38 = event c 38 (.some (.write dst 8)) := by
      have eq : src - 16#64 = dst := by
        rw [BitVec.sub_eq_add_neg]
        exact addrLo
      simp only [observe, source5, Option.map_some]
      exact congrArg (fun a => event c 38 (.some (.write a 8))) eq
    have o6 : observe c s6 42 = event c 42 (.some (.read (src+8) 8)) := by simp [observe, source6]
    have o7 : observe c s7 46 = event c 46 (.some (.write (dst+8) 8)) := by
      have eq : src - 8#64 = dst+8 := by
        rw [BitVec.sub_eq_add_neg]
        exact addrHi
      simp only [observe, source7, Option.map_some]
      exact congrArg (fun a => event c 46 (.some (.write a 8))) eq
    exact trace_cons 20 _ (by decide) r1 before.pc rfl
      (trace_cons 24 _ (by decide) r2 (read_put _ _ _) rfl
      (trace_cons 28 _ (by decide) r3 (read_put _ _ _) rfl
      (trace_cons 32 _ (by decide) r4 (read_put _ _ _) rfl
      (trace_cons 34 _ (by decide) r5 (read_put _ _ _) o4
      (trace_cons 38 _ (by decide) r6 (read_put _ _ _) o5
      (trace_cons 42 _ (by decide) r7 (read_put _ _ _) o6
      (trace_cons 46 _ (by decide) r8 (read_put _ _ _) o7
      (trace_cons 50 _ (by decide) r9 (read_put _ _ _) rfl
      (trace_cons 52 _ (by decide) r10 (read_put _ _ _) rfl (Traced.nil _))))))))))
  · rfl

theorem iteration_traced : IterationTraceExpected := by
  intro c s p i n plat before
  exact iteration_ready c s p i n plat before.ready

theorem iteration : IterationExpected := by
  intro c s p i n plat before small active
  obtain ⟨t, q, trace, after, link, mem⟩ := iteration_traced c s p i n plat before small active
  exact ⟨t, q, traced_steps trace, after, link, mem⟩

end Quic.RangesRemove.RISCV64
