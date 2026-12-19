import Expected.QuicBytesIsRISCV64Baseline
import Proofs.QuicBytesIsRISCV64
import Proofs.QuicEqualRISCV64Call
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM
import Proofs.QuicEqualBaseline

noncomputable section
namespace Quic.BytesIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract
open Quic.Equal (address)
open Quic.Equal.Registered (InsideAccess)
open Quic.Equal.Registered
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem offsetAdd (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem advanceFrame (f : Nat → Prop) (s : RAMMachine) (pc : Address)
    (r : Register) (v : RegisterType r) (h : ScratchRegister r) :
    ProtectedFrame f s (advance s pc r v) :=
  frame_three_registers f s .nextPC (pc + 4#64) (by simp [ScratchRegister])
    r v h .PC (pc + 4#64) (by simp [ScratchRegister])

private theorem pcFrame (f : Nat → Prop) (s : RAMMachine) (p : Address) :
    ProtectedFrame f s (Equal.RISCV64.setPCs s p) :=
  frame_trans (frame_put f s .nextPC p (by simp [ScratchRegister]))
    (frame_put f _ .PC p (by simp [ScratchRegister]))

private theorem atAdvance (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r) :
    (advance s pc r v).regs.get? .PC = some (pc + 4#64) := read_put _ _ _

private theorem readAdvance (s : RAMMachine) (pc : Address) (r q : Register) (v : RegisterType r)
    (ne : q ≠ r) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (advance s pc r v).regs.get? q = s.regs.get? q :=
  (read_put_other _ _ _ _ notPC).trans
    ((read_put_other _ _ _ _ ne).trans (read_put_other _ _ _ _ notNext))

private theorem written (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (notPC : r ≠ .PC) : (advance s pc r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ notPC).trans (read_put _ _ _)

private theorem atSet (s : RAMMachine) (pc : Address) :
    (Equal.RISCV64.setPCs s pc).regs.get? .PC = some pc := read_put _ _ _

private theorem readSet (s : RAMMachine) (pc : Address) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (Equal.RISCV64.setPCs s pc).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ notPC).trans (read_put_other _ _ _ _ notNext)

private theorem readStage (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (known : s.regs.get? r = some v) (notNext : r ≠ .nextPC) :
    (stage s pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ notNext).trans known

private theorem readFramed {k mapping f s t p w}
    (plat : StableOrdinaryRAM s mapping f k) (frame : ProtectedFrame f s t)
    (permit : k p w (.Load .Data)) (grant : Equal.RISCV64.ReadGrant mapping s p w) :
    Equal.RISCV64.ReadGrant mapping t p w := by
  obtain ⟨mstatus, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, translation⟩ := grant.translationMode
  exact ⟨plat.transformLoad s t p frame.1 grant.unmasked,
    ⟨mstatus, (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus, mprv⟩,
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans grant.user,
    ⟨mode, plat.userMode s t mode frame.1 translation⟩,
    plat.transport s t p w _ frame.1 frame.2 permit grant.granted⟩

private theorem fetchFramed {c mapping f s t pc half high}
    (plat : StableOrdinaryRAM s mapping f c) (frame : ProtectedFrame f s t)
    (word : c pc 4 (.InstructionFetch ()))
    (low : c pc 2 (.InstructionFetch ()))
    (upper : c (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : InitialFetchGranules mapping s pc half high) :
    InitialFetchGranules mapping t pc half high :=
  let g := fetchGranules_of_frame plat frame pc half high word low upper
    (initialFetchGranules_to_fetchGranules grant)
  ⟨g.word, g.low, g.upper⟩

private theorem evenOffset (base : Address) (i : Nat) (baseEven : base.toNat % 4 = 0) (iEven : i % 2 = 0) :
    Sail.BitVec.access (address base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  omega

private theorem liveAt {load k mapping phy f s t} (entry : Entry load k mapping phy f s)
    (frame : ProtectedFrame f s t) (i : Site)
    (pc : t.regs.get? .PC = some (address k.entry i.off)) :
    Live mapping t (address k.entry i.off) i := by
  have fits : i.off + 4 ≤ 44 := by cases i <;> decide
  have align : i.off % 2 = 0 := by cases i <;> decide
  have inCode (delta width : Nat) (small : i.off + delta < 44) (inside : i.off + delta + width ≤ 44) :
      scope k (address k.entry i.off + BitVec.ofNat 64 delta) width (.InstructionFetch ()) := by
    rw [offsetAdd]
    exact within _ _ _ _ entry.codeValid small inside
  refine ⟨pc, evenOffset _ _ entry.entryAligned align,
    (frame.1 .misa (by simp [ScratchRegister])).symm.trans entry.misa,
    (frame.1 .senvcfg (by simp [ScratchRegister])).symm.trans entry.supervisor,
    (frame.1 .menvcfg (by simp [ScratchRegister])).symm.trans entry.machine,
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans entry.user, ?_⟩
  exact fetchFramed entry.stable frame (by simpa using inCode 0 4 (by omega) (by omega))
    (by simpa using inCode 0 2 (by omega) (by omega)) (inCode 2 2 (by omega) (by omega)) (entry.code i)

private theorem ownStep {mapping s t u pc i es e} (live : Live mapping s pc i)
    (seen : observe i pc s = some e) (step : Equal.RISCV64.fetchedStep.run s = .ok true t)
    (rest : OwnExecutes t es u) : OwnExecutes s (e :: es) u :=
  .next live.atPC (fetched mapping s pc i live) seen step rest

private theorem tailGrant {k : Equal.Registered.Public} {mapping phy f s t}
    (grant : Equal.RISCV64.Grant k mapping phy f s)
    (frame : ProtectedFrame f s t)
    (ram : StableOrdinaryRAM t mapping f (Equal.RISCV64.scope k) ∧ StableWordRAM t f) :
    Equal.RISCV64.Grant k mapping phy f t := by
  have readCount : k.countPointer ∈ (dataReads .linuxRV k).map (fun r => r.base) := by
    simp [dataReads, region]
  obtain ⟨loans, lease⟩ := grant.input
  refine { grant with
    stableRead := ram.1
    stableWord := ram.2
    misa := (frame.1 .misa (by simp [ScratchRegister])).symm.trans grant.misa
    supervisor := (frame.1 .senvcfg (by simp [ScratchRegister])).symm.trans grant.supervisor
    machine := (frame.1 .menvcfg (by simp [ScratchRegister])).symm.trans grant.machine
    user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans grant.user
    codeFetch := ?_
    countRead := ?_
    firstRead := ?_
    secondRead := ?_
    outputWrite := grant.stableWord.transport s t _ _ frame grant.outputWrite }
  · intro i member
    have sizes : i + 4 ≤ 44 ∨ i = 42 := by
      simp only [Equal.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have valid : (region k.entry 44).Valid := lease.codeValid
    have original := grant.codeFetch i member
    refine ⟨?_, ?_, ?_⟩
    · intro aligned
      obtain ⟨ram, bytes⟩ := original.word aligned
      have inside : i + 4 ≤ 44 := by
        apply sizes.resolve_right
        rintro rfl
        have n : (address k.entry 42).toNat % 4 = 0 := by
          simpa [word_aligned_of_toNat] using aligned
        have a := grant.entryEven
        simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at n
        omega
      exact ⟨grant.stableRead.transport s t _ _ _ frame.1 frame.2
        (show InsideAccess (region k.entry 44) _ _ from within _ _ _ _ valid (by omega) inside)
        ram, bytes⟩
    · intro aligned
      obtain ⟨ram, bytes⟩ := original.low aligned
      exact ⟨grant.stableRead.transport s t _ _ _ frame.1 frame.2
        (show InsideAccess (region k.entry 44) _ _ from within _ _ _ _ valid (by omega) (by omega))
        ram, bytes⟩
    · intro aligned full
      obtain ⟨ram, bytes⟩ := original.upper aligned full
      have inside : i + 4 ≤ 44 := by
        apply sizes.resolve_right
        rintro rfl
        exact (by decide : isRVC (Equal.RISCV64.halfword 42) ≠ false) full
      have permit : InsideAccess (region k.entry 44) (address k.entry i + 2#64) 2 := by
        rw [show address k.entry i + 2#64 = address k.entry (i + 2) from offsetAdd _ _ 2]
        exact within _ _ _ _ valid (by omega) (by omega)
      exact ⟨grant.stableRead.transport s t _ _ _ frame.1 frame.2 permit ram, bytes⟩
  · exact readFramed grant.stableRead frame
      ⟨region k.countPointer 8, by simp [dataReads], permitsBase _ _⟩ grant.countRead
  · intro i hi
    have listed : region k.a k.count ∈ dataReads .linuxRV k := by simp [dataReads]
    exact readFramed grant.stableRead frame
      ⟨_, listed, within _ _ _ _ (lease.readsValid _ listed) hi (by omega)⟩ (grant.firstRead i hi)
  · intro i hi
    have listed : region k.b k.count ∈ dataReads .linuxRV k := by simp [dataReads]
    exact readFramed grant.stableRead frame
      ⟨_, listed, within _ _ _ _ (lease.readsValid _ listed) hi (by omega)⟩ (grant.secondRead i hi)

private theorem linkedTarget {load k mapping phy f s} (e : Entry load k mapping phy f s) :
    address k.entry 28 - 7212#64 = k.tailEntry := by
  rw [e.placed, load.entryIdentity, e.linked, e.placedTail]
  simp only [linkedEntries]
  unfold address
  bv_omega

private theorem ownLoads {load k mapping phy f s} (e : Entry load k mapping phy f s) :
    let a := advance s (address k.entry 0) .x5 (mappedBytes mapping k.n 8)
    let b := advance a (address k.entry 4) .x6 (mappedBytes mapping k.m 8)
    OwnExecutes s [ownEvent k.entry .readN (some (k.n, 8)),
      ownEvent k.entry .readM (some (k.m, 8))] b ∧ ProtectedFrame f s b := by
  intro a b
  have f1 : ProtectedFrame f s a := advanceFrame f s _ .x5 _ (by simp [ScratchRegister])
  have f2 : ProtectedFrame f s b := frame_trans f1 (advanceFrame f a _ .x6 _ (by simp [ScratchRegister]))
  have pc0 : s.regs.get? .PC = some (address k.entry 0) := by simpa [address] using e.pc
  have pc1 : a.regs.get? .PC = some (address k.entry 4) := by
    simpa only [offsetAdd k.entry 0 4] using atAdvance s (address k.entry 0) .x5 (mappedBytes mapping k.n 8)
  have live0 : Live mapping s (address k.entry 0) .readN := liveAt e (frame_refl _ _) .readN pc0
  have live1 : Live mapping a (address k.entry 4) .readM := liveAt e f1 .readM pc1
  have frameN : ProtectedFrame f s (stage s (address k.entry 0)) :=
    frame_put f s .nextPC _ (by simp [ScratchRegister])
  have frameM : ProtectedFrame f s (stage a (address k.entry 4)) :=
    frame_trans f1 (frame_put f a .nextPC _ (by simp [ScratchRegister]))
  have np : (stage s (address k.entry 0)).regs.get? .x11 = some k.n :=
    readStage _ _ _ _ e.count (by decide)
  have mp : a.regs.get? .x13 = some k.m :=
    (readAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.extent
  have mp' : (stage a (address k.entry 4)).regs.get? .x13 = some k.m :=
    readStage _ _ _ _ mp (by decide)
  have nr : (rX_bits (reg 11)).run (stage s (address k.entry 0)) = .ok k.n (stage s (address k.entry 0)) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ np]
  have mr : (rX_bits (reg 13)).run (stage a (address k.entry 4)) = .ok k.m (stage a (address k.entry 4)) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ mp']
  have nGrant := readFramed e.stable frameN (show scope k k.n 8 (.Load .Data) from ⟨rfl, Or.inl rfl⟩) e.readN
  have mGrant := readFramed e.stable frameM (show scope k k.m 8 (.Load .Data) from ⟨rfl, Or.inr rfl⟩) e.readM
  have stepN : Equal.RISCV64.fetchedStep.run s = .ok true a :=
    loaded _ _ _ .readN _ (reg 11) .x5 rfl (by simp) live0 nr nGrant e.nAligned
  have stepM : Equal.RISCV64.fetchedStep.run a = .ok true b :=
    loaded _ _ _ .readM _ (reg 13) .x6 rfl (by simp) live1 mr mGrant e.mAligned
  refine ⟨ownStep live0 ?_ stepN (ownStep live1 ?_ stepM (.stop _)), f2⟩
  · simp [observe, ownEvent, Site.off, e.count]
  · simp [observe, ownEvent, Site.off, mp]

private theorem appendOwn {s t u : RAMMachine} {a b : List Event}
    (first : OwnExecutes s a t) (second : OwnExecutes t b u) : OwnExecutes s (a ++ b) u := by
  induction first with
  | stop => exact second
  | next atPC fetched seen retired _ ih => exact .next atPC fetched seen retired (ih second)

private theorem patchMemEq (s t : RAMMachine) (physical word : Address) (same : s.mem = t.mem) :
    (patchWord s physical word).mem = (patchWord t physical word).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i tail ih => apply ih; simp [patchRAM, same]

private theorem patchAux (s : RAMMachine) (physical word : Address) :
    Equal.RISCV64.sameAux s (patchWord s physical word) := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i tail ih =>
    simp only [List.foldl_cons]
    exact ih (patchRAM s _ _)

private theorem controlFromTail {s t : RAMMachine} (h : Equal.RISCV64.sameRegisters s t) :
    ControlsAgree s t := fun r outside => h r (by
      intro inside
      apply outside
      unfold Equal.RISCV64.EqualScratch at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ScratchRegister])

private theorem movedLocal {load k mapping phy f s t} (e : Entry load k mapping phy f s)
    (frame : ProtectedFrame f s t) (i : Site) (src : regidx) (out : Register) (v : Address)
    (ty : RegisterType out = Address)
    (position :
      (i = .saveN ∧ src = reg 11 ∧ out = .x5 ∨ i = .moveQ ∧ src = reg 12 ∧ out = .x11 ∨
       i = .moveN ∧ src = reg 5 ∧ out = .x12 ∨ i = .moveOut ∧ src = reg 14 ∧ out = .x13 ∨
       i = .status ∧ src = reg 0 ∧ out = .x10))
    (pc : t.regs.get? .PC = some (address k.entry i.off))
    (read : (rX_bits src).run (stage t (address k.entry i.off)) =
      .ok v (stage t (address k.entry i.off))) :
    OwnExecutes t [ownEvent k.entry i] (advance t (address k.entry i.off) out (ty.symm ▸ v)) := by
  have live := liveAt e frame i pc
  refine ownStep live ?_ (moved _ _ _ i v src out ty position live read) (.stop _)
  rcases position with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rfl

private theorem auxTrans {s t u : RAMMachine} (first : Equal.RISCV64.sameAux s t)
    (second : Equal.RISCV64.sameAux t u) : Equal.RISCV64.sameAux s u :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1,
   first.2.2.1.trans second.2.2.1, first.2.2.2.trans second.2.2.2⟩

theorem checkedTransfer (load : Load .linuxRV) (k : Public) (mapping : LinuxMapping)
    (physicalAt : Address → Address) (footprint : Nat → Prop) (s : RAMMachine)
    (entry : Entry load k mapping physicalAt footprint s) :
    ∃ t, Invocation k.tailEntry s (publicTrace k mapping) t ∧
      t.regs.get? .PC = some k.resume ∧ t.regs.get? .x10 = some 0 ∧
      ControlsAgree s t ∧ Equal.RISCV64.sameAux s t ∧
      t.mem = (patchWord s (physicalAt k.output) (reference mapping.byteAt k.p k.q
        (mappedBytes mapping k.n 8).toNat (mappedBytes mapping k.m 8).toNat).2).mem ∧
      (publicTrace k mapping).length ≤ 9 * (mappedBytes mapping k.n 8).toNat + 18 ∧
      transfer k mapping physicalAt footprint s (publicTrace k mapping) t := by
  let n := mappedBytes mapping k.n 8
  let m := mappedBytes mapping k.m 8
  let atOff := address k.entry
  have addOff (i j : Nat) : atOff i + BitVec.ofNat 64 j = atOff (i + j) := offsetAdd k.entry i j
  let a := advance s (atOff 0) .x5 n
  let b := advance a (atOff 4) .x6 m
  obtain ⟨initial, frameB⟩ := ownLoads entry
  change OwnExecutes s [_, _] b at initial
  change ProtectedFrame footprint s b at frameB
  have pcB : b.regs.get? .PC = some (atOff 8) := by
    simpa only [addOff 4 4] using atAdvance a (atOff 4) .x6 m
  have atN : b.regs.get? .x5 = some n :=
    (readAdvance a _ _ _ _ (by decide) (by decide) (by decide)).trans (written s _ _ _ (by decide))
  have atM : b.regs.get? .x6 = some m := written a _ _ _ (by decide)
  have liveB : Live mapping b (atOff 8) .compare := liveAt entry frameB .compare pcB
  have targetEven : Sail.BitVec.access (atOff 8 + 24#64) 0 = 0#1 := by
    rw [addOff 8 24]
    exact evenOffset _ _ entry.entryAligned (by decide)
  have splitBy := branched _ _ _ _ _ liveB atN atM targetEven
  by_cases same : n = m
  · let c := Equal.RISCV64.setPCs b (atOff 12)
    let d := advance c (atOff 12) .x5 k.n
    let e := advance d (atOff 16) .x11 k.q
    let f := advance e (atOff 20) .x12 k.n
    let g := advance f (atOff 24) .x13 k.output
    let mid := Equal.RISCV64.setPCs g k.tailEntry
    have frameC := frame_trans frameB (pcFrame footprint b (atOff 12))
    have frameD := frame_trans frameC (advanceFrame footprint c (atOff 12) .x5 k.n (by simp [ScratchRegister]))
    have frameE := frame_trans frameD (advanceFrame footprint d (atOff 16) .x11 k.q (by simp [ScratchRegister]))
    have frameF := frame_trans frameE (advanceFrame footprint e (atOff 20) .x12 k.n (by simp [ScratchRegister]))
    have frameG := frame_trans frameF (advanceFrame footprint f (atOff 24) .x13 k.output (by simp [ScratchRegister]))
    have frameMid := frame_trans frameG (pcFrame footprint g k.tailEntry)
    have stepC : Equal.RISCV64.fetchedStep.run b = .ok true c := by
      simpa only [if_pos same, addOff 8 4] using splitBy
    have sourceD : (stage c (atOff 12)).regs.get? .x11 = some k.n := by
      apply readStage c _ _ _ _ (by decide)
      simpa (disch := decide) only [c, b, a, readSet, readAdvance] using entry.count
    have sourceE : (stage d (atOff 16)).regs.get? .x12 = some k.q := by
      apply readStage d _ _ _ _ (by decide)
      simpa (disch := decide) only [d, c, b, a, readSet, readAdvance] using entry.second
    have sourceF : (stage e (atOff 20)).regs.get? .x5 = some k.n := by
      apply readStage e _ _ _ _ (by decide)
      simp (disch := decide) only [e, d, readAdvance, written]
    have sourceG : (stage f (atOff 24)).regs.get? .x14 = some k.output := by
      apply readStage f _ _ _ _ (by decide)
      simpa (disch := decide) only [f, e, d, c, b, a, readSet, readAdvance] using entry.output
    have stepD : OwnExecutes c [ownEvent k.entry .saveN] d := by
      apply movedLocal entry frameC .saveN (reg 11) .x5 k.n rfl (by simp) (atSet _ _)
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Site.off, atOff]
      exact run_read _ .x11 _ sourceD
    have stepE : OwnExecutes d [ownEvent k.entry .moveQ] e := by
      apply movedLocal entry frameD .moveQ (reg 12) .x11 k.q rfl (by simp)
      · simpa only [Site.off, addOff 12 4] using atAdvance c (atOff 12) .x5 k.n
      · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Site.off, atOff]
        exact run_read _ .x12 _ sourceE
    have stepF : OwnExecutes e [ownEvent k.entry .moveN] f := by
      apply movedLocal entry frameE .moveN (reg 5) .x12 k.n rfl (by simp)
      · simpa only [Site.off, addOff 16 4] using atAdvance d (atOff 16) .x11 k.q
      · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Site.off, atOff]
        exact run_read _ .x5 _ sourceF
    have stepG : OwnExecutes f [ownEvent k.entry .moveOut] g := by
      apply movedLocal entry frameF .moveOut (reg 14) .x13 k.output rfl (by simp)
      · simpa only [Site.off, addOff 20 4] using atAdvance e (atOff 20) .x12 k.n
      · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Site.off, atOff]
        exact run_read _ .x14 _ sourceG
    have readyJump : Live mapping g (atOff 28) .tail := by
      apply liveAt entry frameG .tail
      simpa only [Site.off, addOff 24 4] using atAdvance f (atOff 24) .x13 k.output
    have tailLease := entry.equalGrant same
    have jumpAddress : atOff 28 - 7212#64 = k.tailEntry := linkedTarget entry
    have jumpEven : Sail.BitVec.access (atOff 28 - 7212#64) 0 = 0#1 := by
      rw [jumpAddress]
      simpa [address] using evenOffset k.tailEntry 0 tailLease.entryEven (by decide)
    have jumpRun : Equal.RISCV64.fetchedStep.run g = .ok true mid := by
      simpa only [jumpAddress] using jumped _ _ _ readyJump jumpEven
    have lead : OwnExecutes b (ownEvent k.entry .compare ::
        ([.saveN, .moveQ, .moveN, .moveOut, .tail].map fun i => ownEvent k.entry i)) mid :=
      ownStep liveB rfl stepC
        (appendOwn stepD (appendOwn stepE (appendOwn stepF (appendOwn stepG
          (ownStep readyJump rfl jumpRun (.stop mid))))))
    have joined := appendOwn initial lead
    have own : OwnExecutes s ([ownEvent k.entry .readN (some (k.n, 8)),
        ownEvent k.entry .readM (some (k.m, 8)), ownEvent k.entry .compare] ++
        ([.saveN, .moveQ, .moveN, .moveOut, .tail].map fun i => ownEvent k.entry i)) mid :=
      joined
    have ready : Equal.RISCV64.Entry (k.equalKey mapping) mapping physicalAt footprint mid := by
      refine ⟨tailGrant tailLease frameMid (entry.tailRAM same _ frameMid), rfl, atSet _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa (disch := decide) only [mid, g, f, e, d, c, b, a, readSet, readAdvance, Public.equalKey] using entry.first
      · simp (disch := decide) only [mid, g, f, e, readSet, readAdvance, written, Public.equalKey]
      · simp (disch := decide) only [mid, g, f, readSet, readAdvance, written, Public.equalKey]
      · simp (disch := decide) only [mid, g, readSet, written, Public.equalKey]
      · exact (frameMid.1 .x1 (by simp [ScratchRegister])).symm.trans entry.link
      · exact (frameMid.1 .x2 (by simp [ScratchRegister])).symm.trans entry.stack
    obtain ⟨t, run, bound, ret, _, status, _, _, _, _, _, frame, aux, mem⟩ :=
      Equal.RISCV64.fetchedCall _ _ _ _ _ ready
    have auxMid : Equal.RISCV64.sameAux s mid := ⟨rfl, rfl, rfl, rfl⟩
    have sameNat : n.toNat = m.toNat := congrArg BitVec.toNat same
    refine ⟨t, ?_, ret, status, controls_trans frameMid.1 (controlFromTail frame), auxTrans auxMid aux, ?_, ?_, ?_⟩
    · change mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 at same
      simpa only [publicTrace, if_pos same, ← List.append_assoc] using Invocation.tail own (atSet _ _) run
    · rw [reference, if_pos sameNat]
      exact mem.trans (patchMemEq mid s _ _ rfl)
    · change mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 at same
      simp only [publicTrace, if_pos same, List.length_append, List.length_cons, List.length_nil, List.length_map]
      change (Equal.RISCV64.traceAt (k.equalKey mapping)).length = 9 * (mappedBytes mapping k.n 8).toNat + 10 at bound
      omega
    · refine ⟨fun no => (no same).elim, fun _ => ⟨_, _, mid, own, ready, run, ?_⟩⟩
      change mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 at same
      simp only [publicTrace, if_pos same, List.append_assoc]
  · let c := Equal.RISCV64.setPCs b (atOff 32)
    let staged := stage c (atOff 32)
    let changed := patchWord staged (physicalAt k.output) 0
    let d := put changed .PC (atOff 36)
    let e := advance d (atOff 36) .x10 0
    let t := Equal.RISCV64.setPCs e k.resume
    have frameC := frame_trans frameB (pcFrame footprint b (atOff 32))
    have frameStage := frame_trans frameC (frame_put footprint c .nextPC (atOff 32 + 4#64) (by simp [ScratchRegister]))
    have frameChanged := frame_trans frameStage (frame_patchWord footprint staged (physicalAt k.output) 0 entry.physicalSeparate)
    have frameD := frame_trans frameChanged (frame_put footprint changed .PC (atOff 36) (by simp [ScratchRegister]))
    have frameE := frame_trans frameD (advanceFrame footprint d (atOff 36) .x10 0 (by simp [ScratchRegister]))
    have frameT := frame_trans frameE (pcFrame footprint e k.resume)
    have stepC : Equal.RISCV64.fetchedStep.run b = .ok true c := by
      simpa only [if_neg same, addOff 8 24] using splitBy
    have storeLive : Live mapping c (atOff 32) .store := liveAt entry frameC .store (atSet _ _)
    have outC : c.regs.get? .x14 = some k.output := by
      simpa (disch := decide) only [c, b, a, readSet, readAdvance] using entry.output
    have writeGrant := entry.stableWord.transport s staged _ _ frameStage entry.outputWrite
    have stepD : Equal.RISCV64.fetchedStep.run c = .ok true d := by
      simpa only [d, changed, staged, addOff 32 4] using
        stored _ _ _ _ _ storeLive outC entry.outputAligned writeGrant
    have storeEvent : observe .store (atOff 32) c = some (ownEvent k.entry .store none (some (k.output, 8))) := by
      simp [observe, ownEvent, Site.off, outC, atOff]
    have stepE : OwnExecutes d [ownEvent k.entry .status] e := by
      apply movedLocal entry frameD .status (reg 0) .x10 0 rfl (by simp)
      · exact read_put _ _ _
      · simp [rX_bits, rX, reg, Sail.BitVec.toNatInt, zero_reg, regval_from_reg]
        rfl
    have returnLive : Live mapping e (atOff 40) .finish := by
      apply liveAt entry frameE .finish
      simpa only [Site.off, addOff 36 4] using atAdvance d (atOff 36) .x10 0
    have linkE := (frameE.1 .x1 (by simp [ScratchRegister])).symm.trans entry.link
    have stepT : Equal.RISCV64.fetchedStep.run e = .ok true t :=
      returned _ _ _ _ returnLive linkE entry.resumeEven
    have lead : OwnExecutes b [ownEvent k.entry .compare, ownEvent k.entry .store none (some (k.output, 8)),
        ownEvent k.entry .status, ownEvent k.entry .finish] t :=
      ownStep liveB rfl stepC
        (ownStep storeLive storeEvent stepD (appendOwn stepE (ownStep returnLive rfl stepT (.stop t))))
    have own : OwnExecutes s (publicTrace k mapping) t := by
      change mappedBytes mapping k.n 8 ≠ mappedBytes mapping k.m 8 at same
      simp only [publicTrace, if_neg same]
      have joined := appendOwn initial lead
      exact joined
    have diffNat : n.toNat ≠ m.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have effects : Equal.RISCV64.sameAux s t := by
      have before : Equal.RISCV64.sameAux s staged := ⟨rfl, rfl, rfl, rfl⟩
      have after : Equal.RISCV64.sameAux changed t := ⟨rfl, rfl, rfl, rfl⟩
      exact auxTrans before (auxTrans (patchAux staged _ _) after)
    refine ⟨t, Invocation.direct own, atSet _ _, ?_, frameT.1, effects, ?_, ?_, ?_⟩
    · exact (readSet e _ .x10 (by decide) (by decide)).trans (written d _ .x10 0 (by decide))
    · rw [reference, if_neg diffNat]
      exact patchMemEq staged s _ _ rfl
    · change mappedBytes mapping k.n 8 ≠ mappedBytes mapping k.m 8 at same
      simp [publicTrace, if_neg same]
    · exact ⟨fun _ => own, fun eq => (same eq).elim⟩

theorem linuxCall : LinuxExpected := by
  intro load k mapping physicalAt footprint s entry
  obtain ⟨t, run, pc, status, frame, aux, mem, length, _⟩ :=
    checkedTransfer load k mapping physicalAt footprint s entry
  exact ⟨t, run, pc, status, frame, aux, mem, length⟩

end Quic.BytesIs.RISCV64
