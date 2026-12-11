import Expected.QuicEqualRISCV64Call
import Proofs.QuicEqualRISCV64RAM
import Proofs.QuicEqualBaseline
import Proofs.QuicEqualReference

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Registered
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem pcAdd (base : Address) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem pcInc (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i+1) := pcAdd base i 1

private theorem pcBack (base : Address) :
    address base 26 + (-22 : Address) = address base 4 := by
  change base + 26#64 + (-22 : Address) = base + 4#64
  rw [BitVec.add_assoc]
  rfl

private theorem pcEven (base : Address) (i : Nat) (aligned : base.toNat % 4 = 0) (even : i % 2 = 0) :
    Sail.BitVec.access (address base i) 0 = 0#1 := by
  have parity : (address base i).toNat % 2 = 0 := by
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    omega
  exact halfword_aligned_of_toNat _ parity

theorem fetchWidthFit (base : Address) (off width : Nat)
    (aligned : base.toNat % 4 = 0) (size : off + width ≤ 44) (small : off + 4 ≤ 44 ∨ off % 4 ≠ 0) :
    off + fetchWidth (address base off) width ≤ 44 := by
  unfold fetchWidth
  split
  · rename_i al
    apply small.resolve_right
    have eq : (address base off).toNat % 4 = 0 := by
      simpa [word_aligned_of_toNat] using al
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at eq
    omega
  · exact size

private theorem observedAt {map : LinuxMapping} {s t u : RAMMachine}
    {pc : Address} {offset : Nat} {tail : List Registered.Event} {event : Registered.Event}
    (live : Live map s pc offset) (member : offset ∈ sites)
    (width : Nat) (inst : instruction) (decode : expandedAt offset = some (width, inst))
    (obs : observe pc width inst s = some event) (exec : fetchedStep.run s = .ok true t)
    (rest : Executes t tail u) : Executes s (event :: tail) u := by
  have fetched : fetchDecode.run s = .ok (some (width, inst)) s := by
    simpa only [decode] using sourceDecoded live member
  exact .next live.atPC fetched obs exec rest

private theorem appendRun {s t u : RAMMachine} {before after : List Registered.Event}
    (first : Executes s before t) (second : Executes t after u) : Executes s (before ++ after) u := by
  induction first with
  | stop => exact second
  | next pc fetched obs ran _ ih => exact .next pc fetched obs ran (ih second)

private theorem samePut (s : RAMMachine) (r : Register) (v : RegisterType r)
    (scratch : EqualScratch r) : sameRegisters s (put s r v) := by
  intro q keep
  exact (read_put_other s r q v (fun e => keep (e ▸ scratch))).symm

private theorem sameTrans {s t u : RAMMachine}
    (first : sameRegisters s t) (second : sameRegisters t u) : sameRegisters s u :=
  fun r keep => (first r keep).trans (second r keep)

private theorem samePC (s : RAMMachine) (pc : Address) : sameRegisters s (setPCs s pc) :=
  sameTrans (samePut s .nextPC pc (by simp [EqualScratch]))
    (samePut _ .PC pc (by simp [EqualScratch]))

private theorem sameAdvance (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (scratch : EqualScratch r) : sameRegisters s (advanceReg s pc r v) :=
  sameTrans (sameTrans (samePut s .nextPC pc (by simp [EqualScratch])) (samePut _ r v scratch))
    (samePut _ .PC pc (by simp [EqualScratch]))

private theorem framePC (f : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ProtectedFrame f s (setPCs s pc) :=
  frame_trans (frame_put f s .nextPC pc (by simp [ScratchRegister]))
    (frame_put f _ .PC pc (by simp [ScratchRegister]))

private theorem frameAdvance (f : Nat → Prop) (s : RAMMachine) (pc : Address)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) :
    ProtectedFrame f s (advanceReg s pc r v) :=
  frame_three_registers f s .nextPC pc (by simp [ScratchRegister]) r v scratch
    .PC pc (by simp [ScratchRegister])

private theorem registerPC (s : RAMMachine) (pc : Address) (r : Register)
    (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) :
    (setPCs s pc).regs.get? r = s.regs.get? r := by
  simp [setPCs, read_put_other, h1, h2]

private theorem registerAdvance (s : RAMMachine) (pc : Address) (r w : Register)
    (v : RegisterType w) (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) (h3 : r ≠ w) :
    (advanceReg s pc w v).regs.get? r = s.regs.get? r := by
  simp [advanceReg, read_put_other, h1, h2, h3]

private theorem writtenReg (s : RAMMachine) (pc : Address) (r : Register)
    (v : RegisterType r) (ne : r ≠ .PC) : (advanceReg s pc r v).regs.get? r = some v := by
  simp [advanceReg, read_put, read_put_other, ne]

private theorem readFramed {k mapping physicalAt f s t p w}
    (g : Grant k mapping physicalAt f s) (frame : ProtectedFrame f s t)
    (inside : scope k p w (.Load .Data)) (read : ReadGrant mapping s p w) :
    ReadGrant mapping t p w := by
  obtain ⟨status, oldStatus, mprv⟩ := read.mstatus
  obtain ⟨mode, oldMode⟩ := read.translationMode
  refine ⟨g.stableRead.transformLoad s t p frame.1 read.unmasked,
    ⟨status, ?_, mprv⟩, ?_, ⟨mode, g.stableRead.userMode s t mode frame.1 oldMode⟩,
    g.stableRead.transport s t p w _ frame.1 frame.2 inside read.granted⟩
  · rw [← frame.1 .mstatus (by simp [ScratchRegister])]
    exact oldStatus
  · rw [← frame.1 .cur_privilege (by simp [ScratchRegister])]
    exact read.user

private theorem pcWritten (s : RAMMachine) (r : Register) (v : RegisterType r) (pc : Address) :
    (advanceReg s pc r v).regs.get? .PC = some pc := read_put _ _ _

private theorem codeBound (off : Nat) (member : off ∈ sites) :
    off ≤ 42 ∧ off % 2 = 0 ∧ (off + 4 ≤ 44 ∨ off = 42) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fetchFramed {k mapping physicalAt f s t}
    (g : Grant k mapping physicalAt f s) (frame : ProtectedFrame f s t)
    (off : Nat) (member : off ∈ sites) (pc : t.regs.get? .PC = some (address k.entry off)) :
    Live mapping t (address k.entry off) off := by
  obtain ⟨loans, held⟩ := g.input
  have valid : (region k.entry 44).Valid := held.codeValid
  obtain ⟨inside, even, four⟩ := codeBound off member
  have initial := g.codeFetch off member
  refine ⟨pc, pcEven _ _ g.entryEven even, ?_, ?_, ?_, ?_, ?_⟩
  · exact (frame.1 .misa (by simp [ScratchRegister])).symm.trans g.misa
  · exact (frame.1 .senvcfg (by simp [ScratchRegister])).symm.trans g.supervisor
  · exact (frame.1 .menvcfg (by simp [ScratchRegister])).symm.trans g.machine
  · exact (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans g.user
  · constructor
    · intro alignment
      obtain ⟨grant, bytes⟩ := initial.word alignment
      have fits : off + 4 ≤ 44 := by
        apply four.resolve_right
        intro last
        subst off
        have aligned : (address k.entry 42).toNat % 4 = 0 := by
          simpa [word_aligned_of_toNat] using alignment
        have base := g.entryEven
        simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at aligned
        omega
      exact ⟨g.stableRead.transport s t _ 4 _ frame.1 frame.2
        (show InsideAccess (region k.entry 44) _ _ from within _ _ _ _ valid (by omega) fits) grant, bytes⟩
    · intro alignment
      obtain ⟨grant, bytes⟩ := initial.low alignment
      exact ⟨g.stableRead.transport s t _ 2 _ frame.1 frame.2
        (show InsideAccess (region k.entry 44) _ _ from within _ _ _ _ valid (by omega) (by omega)) grant, bytes⟩
    · intro alignment full
      obtain ⟨grant, bytes⟩ := initial.upper alignment full
      have fits : off + 4 ≤ 44 := by
        apply four.resolve_right
        intro last
        subst off
        exact (by decide : isRVC (halfword 42) ≠ false) full
      have scopeUpper : InsideAccess (region k.entry 44) (address k.entry off + 2#64) 2 := by
        rw [pcAdd k.entry off 2]
        exact within _ _ _ _ valid (by omega) (by omega)
      exact ⟨g.stableRead.transport s t _ 2 _ frame.1 frame.2 scopeUpper grant, bytes⟩

private theorem stageRead {k mapping physicalAt f s t p w}
    (g : Grant k mapping physicalAt f s) (frame : ProtectedFrame f s t)
    (next : Address) (inside : scope k p w (.Load .Data)) (grant : ReadGrant mapping s p w) :
    ReadGrant mapping (put t .nextPC next) p w :=
  readFramed g (frame_trans frame (frame_put f _ .nextPC next (by simp [ScratchRegister]))) inside grant

private theorem inputInside (k : Public) {loans} (held : Leases .linuxRV k loans)
    (i : Nat) (small : i < k.count) (base : Address) (mem : region base k.count ∈ dataReads .linuxRV k) :
    scope k (address base i) 1 (.Load .Data) :=
  ⟨_, mem, within _ _ _ _ (held.readsValid _ mem) small (by omega)⟩

private theorem advanceAt {map s pc off r v change} (type : RegisterType r = Address)
    (site : AdvanceSite off r change) (live : Live map s pc off)
    (register : s.regs.get? r = some (type.symm ▸ v)) :
    fetchedStep.run s = .ok true (advanceReg s (pc + 2#64) r (type.symm ▸ (v+change))) :=
  advance map s pc v change off r type site live.atPC register live.aligned (zca_enabled _ live.misa)
    (landing_pads_disabled _ live.user
      (user_landing_disabled _ live.misa live.supervisor live.machine)) live.image

private theorem sameRefl (s : RAMMachine) : sameRegisters s s := fun _ _ => rfl

private theorem initialRun {k map phy f s} (h : Entry k map phy f s) :
    let a := advanceReg s (address k.entry 2) .x12 (mappedBytes map k.countPointer 8)
    let t := advanceReg a (address k.entry 4) .x14 0
    Executes s (entryTrace k) t ∧ ProtectedFrame f s t ∧ sameRegisters s t := by
  intro a t
  obtain ⟨loans, held⟩ := h.grant.input
  have entryPC : s.regs.get? .PC = some (address k.entry 0) := by simpa [address] using h.pc
  have live0 := fetchFramed h.grant (frame_refl f s) 0 (by decide) entryPC
  have frame1 : ProtectedFrame f s a := frameAdvance _ _ _ _ _ (by simp [ScratchRegister])
  have live2 := fetchFramed h.grant frame1 2 (by decide) (pcWritten s .x12 _ _)
  have count := mappedCount map s (address k.entry 0) k.countPointer live0 h.countPtr held.countAligned
  have read : scope k k.countPointer 8 (.Load .Data) :=
    ⟨_, by simp [dataReads], permitsBase _ _⟩
  have one : fetchedStep.run s = .ok true a := by
    simpa only [pcAdd k.entry 0 2, a, advanceReg] using
      count (stageRead h.grant (frame_refl f s) (address k.entry 0 + 2#64) read h.grant.countRead)
  have two : fetchedStep.run a = .ok true t := by
    simpa only [pcAdd k.entry 2 2, t, advanceReg] using
      clearRegister map a (address k.entry 2) 2 .x14 rfl .setup live2
  refine ⟨?_, frame_trans frame1 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister])),
    sameTrans (sameAdvance s _ .x12 _ (by simp [EqualScratch]))
      (sameAdvance a _ .x14 _ (by simp [EqualScratch]))⟩
  apply observedAt live0 (by decide) _ _ rfl ?_ one
  · exact observedAt live2 (by decide) _ _ rfl rfl two (.stop _)
  · simp [observe, atOffset, h.countPtr, show sign_extend (m := 64) (0#12) = 0#64 from rfl] <;> rfl

private abbrev PC (s : RAMMachine) (pc : Address) := s.regs.get? .PC = some pc

private theorem atBranch {k map phy f init s} (g : Grant k map phy f init)
    (frame : ProtectedFrame f init s) (pc : PC s (address k.entry 4))
    (count : Address) (got : s.regs.get? .x12 = some count) :
    fetchedStep.run s = .ok true
      (setPCs s (if count = 0 then address k.entry 28 else address k.entry 6)) := by
  have live := fetchFramed g frame 4 (by decide) pc
  have even := pcEven k.entry 28 g.entryEven (by decide)
  have run := branch map s (address k.entry 4) count live got (by
    rwa [pcAdd k.entry 4 24])
  have target : address k.entry 4 + (24 : Address) = address k.entry 28 := pcAdd k.entry 4 24
  simpa only [branchResult, setPCs, beq_iff_eq, target, pcAdd k.entry 4 2] using run

private theorem atJump {k map phy f init s} (g : Grant k map phy f init)
    (frame : ProtectedFrame f init s) (pc : PC s (address k.entry 26)) :
    fetchedStep.run s = .ok true (setPCs s (address k.entry 4)) := by
  have live := fetchFramed g frame 26 (by decide) pc
  have even := pcEven k.entry 4 g.entryEven (by decide)
  have run := backwardJump map s (address k.entry 26) 26 (-22) rfl rfl live (by
    rwa [pcBack])
  simpa only [pcBack, setPCs] using run

private structure LoopAt (k : Public) (f : Nat → Prop) (initial s : RAMMachine)
    (i : Nat) (count acc : Address) : Prop where
  atPC : PC s (address k.entry 4)
  a : s.regs.get? .x10 = some (address k.a i)
  b : s.regs.get? .x11 = some (address k.b i)
  remaining : s.regs.get? .x12 = some count
  acc : s.regs.get? .x14 = some acc
  frame : ProtectedFrame f initial s
  registers : sameRegisters initial s
  aux : sameAux initial s
  memory : s.mem = initial.mem

private theorem oneIteration {k map phy f init s i count acc}
    (g : Grant k map phy f init) (ready : LoopAt k f init s i count acc)
    (inBounds : i < k.count) (more : count ≠ 0) :
    ∃ t, Executes s (iteration k.entry (address k.a i) (address k.b i)) t ∧
      LoopAt k f init t (i+1) (count - 1)
        (reduce acc (map.byteAt (address k.a i)) (map.byteAt (address k.b i))) := by
  obtain ⟨loans, held⟩ := g.input
  let a := address k.a i
  let b := address k.b i
  let x := (map.byteAt a).zeroExtend 64
  let y := (map.byteAt b).zeroExtend 64
  let z := x ^^^ y
  let nextAcc := acc ||| z
  let t6 := setPCs s (address k.entry 6)
  let t10 := advanceReg t6 (address k.entry 10) .x15 x
  let t14 := advanceReg t10 (address k.entry 14) .x16 y
  let t18 := advanceReg t14 (address k.entry 18) .x15 z
  let t20 := advanceReg t18 (address k.entry 20) .x14 nextAcc
  let t22 := advanceReg t20 (address k.entry 22) .x10 (address a 1)
  let t24 := advanceReg t22 (address k.entry 24) .x11 (address b 1)
  let t26 := advanceReg t24 (address k.entry 26) .x12 (count - 1)
  let t4 := setPCs t26 (address k.entry 4)
  have f6 : ProtectedFrame f init t6 := frame_trans ready.frame (framePC f s _)
  have f10 : ProtectedFrame f init t10 := frame_trans f6 (frameAdvance f t6 _ .x15 x (by simp [ScratchRegister]))
  have f14 : ProtectedFrame f init t14 := frame_trans f10 (frameAdvance f t10 _ .x16 y (by simp [ScratchRegister]))
  have f18 : ProtectedFrame f init t18 := frame_trans f14 (frameAdvance f t14 _ .x15 z (by simp [ScratchRegister]))
  have f20 : ProtectedFrame f init t20 := frame_trans f18 (frameAdvance f t18 _ .x14 nextAcc (by simp [ScratchRegister]))
  have f22 : ProtectedFrame f init t22 := frame_trans f20 (frameAdvance f t20 _ .x10 _ (by simp [ScratchRegister]))
  have f24 : ProtectedFrame f init t24 := frame_trans f22 (frameAdvance f t22 _ .x11 _ (by simp [ScratchRegister]))
  have f26 : ProtectedFrame f init t26 := frame_trans f24 (frameAdvance f t24 _ .x12 _ (by simp [ScratchRegister]))
  have l4 := fetchFramed g ready.frame 4 (by decide) ready.atPC
  have l6 := fetchFramed g f6 6 (by decide) (read_put _ _ _)
  have l10 := fetchFramed g f10 10 (by decide) (read_put _ _ _)
  have l14 := fetchFramed g f14 14 (by decide) (read_put _ _ _)
  have l18 := fetchFramed g f18 18 (by decide) (read_put _ _ _)
  have l20 := fetchFramed g f20 20 (by decide) (read_put _ _ _)
  have l22 := fetchFramed g f22 22 (by decide) (read_put _ _ _)
  have l24 := fetchFramed g f24 24 (by decide) (read_put _ _ _)
  have l26 := fetchFramed g f26 26 (by decide) (read_put _ _ _)
  have t6a : t6.regs.get? .x10 = some a := by
    simpa [t6, registerPC, reduceCtorEq, a] using ready.a
  have t10b : t10.regs.get? .x11 = some b := by
    simpa [t10, t6, registerAdvance, registerPC, reduceCtorEq, b] using ready.b
  have t14x : t14.regs.get? .x15 = some x := by
    simp [t14, t10, registerAdvance, reduceCtorEq, writtenReg]
  have t14y : t14.regs.get? .x16 = some y := writtenReg _ _ _ _ (by decide)
  have t18acc : t18.regs.get? .x14 = some acc := by
    simpa [t18, t14, t10, t6, registerAdvance, registerPC, reduceCtorEq] using ready.acc
  have t18z : t18.regs.get? .x15 = some z := writtenReg _ _ _ _ (by decide)
  have t20a : t20.regs.get? .x10 = some a := by
    simpa [t20, t18, t14, t10, registerAdvance, reduceCtorEq] using t6a
  have t22b : t22.regs.get? .x11 = some b := by
    simpa [t22, t20, t18, t14, registerAdvance, reduceCtorEq] using t10b
  have t24count : t24.regs.get? .x12 = some count := by
    simpa [t24, t22, t20, t18, t14, t10, t6, registerAdvance, registerPC, reduceCtorEq] using ready.remaining
  have e4 : fetchedStep.run s = .ok true t6 := by
    have moreBits : count ≠ 0#64 := more
    simpa [t6, moreBits] using atBranch g ready.frame ready.atPC count ready.remaining
  have e6 : fetchedStep.run t6 = .ok true t10 := by
    have access := inputInside k held i inBounds k.a (by simp [dataReads])
    have read := stageRead g f6 (address k.entry 6 + 4#64) access (g.firstRead i inBounds)
    simpa only [pcAdd k.entry 6 4, t10, advanceReg, a, x, mappedBytes] using
      mappedInput map t6 (address k.entry 6) a 6 .x10 .x15 rfl rfl .first l6 t6a read
  have e10 : fetchedStep.run t10 = .ok true t14 := by
    have access := inputInside k held i inBounds k.b (by simp [dataReads])
    have read := stageRead g f10 (address k.entry 10 + 4#64) access (g.secondRead i inBounds)
    simpa only [pcAdd k.entry 10 4, t14, advanceReg, b, y, mappedBytes] using
      mappedInput map t10 (address k.entry 10) b 10 .x11 .x16 rfl rfl .second l10 t10b read
  have e14 : fetchedStep.run t14 = .ok true t18 := by
    simpa only [pcAdd k.entry 14 4, t18, advanceReg, z] using
      xorStep map t14 (address k.entry 14) x y l14 t14x t14y
  have e18 : fetchedStep.run t18 = .ok true t20 := by
    simpa only [pcAdd k.entry 18 2, t20, advanceReg, nextAcc] using
      orStep map t18 (address k.entry 18) acc z l18 t18acc t18z
  have e20 : fetchedStep.run t20 = .ok true t22 := by
    simpa only [pcAdd k.entry 20 2, t22] using advanceAt rfl .first l20 t20a
  have e22 : fetchedStep.run t22 = .ok true t24 := by
    simpa only [pcAdd k.entry 22 2, t24] using advanceAt rfl .second l22 t22b
  have e24 : fetchedStep.run t24 = .ok true t26 := by
    simpa only [pcAdd k.entry 24 2, t26, BitVec.sub_eq_add_neg] using
      advanceAt rfl .count l24 t24count
  have e26 : fetchedStep.run t26 = .ok true t4 := atJump g f26 l26.atPC
  refine ⟨t4, ?_, ?_⟩
  · apply observedAt l4 (by decide) _ _ rfl rfl e4
    have seen6 : observe (address k.entry 6) 4 (.LOAD (0, .Regidx 10, .Regidx 15, true, 1)) t6 =
        some (atOffset k.entry 6 4 (some (a, 1))) := by
      simp [observe, atOffset, t6a] <;> rfl
    apply observedAt l6 (by decide) _ _ rfl seen6 e6
    have seen10 : observe (address k.entry 10) 4 (.LOAD (0, .Regidx 11, .Regidx 16, true, 1)) t10 =
        some (atOffset k.entry 10 4 (some (b, 1))) := by
      simp [observe, atOffset, t10b] <;> rfl
    apply observedAt l10 (by decide) _ _ rfl seen10 e10
    apply observedAt l14 (by decide) _ _ rfl rfl e14
    apply observedAt l18 (by decide) _ _ rfl rfl e18
    apply observedAt l20 (by decide) _ _ rfl rfl e20
    apply observedAt l22 (by decide) _ _ rfl rfl e22
    apply observedAt l24 (by decide) _ _ rfl rfl e24
    exact observedAt l26 (by decide) _ _ rfl rfl e26 (.stop _)
  · refine ⟨read_put _ _ _, ?_, ?_, ?_, ?_, frame_trans f26 (framePC _ _ _), ?_, ready.aux, ready.memory⟩
    · simp [t4, t26, t24, t22, a, registerPC, registerAdvance, reduceCtorEq, writtenReg, pcInc]
    · simp [t4, t26, t24, b, registerPC, registerAdvance, reduceCtorEq, writtenReg, pcInc]
    · simp [t4, t26, registerPC, reduceCtorEq, writtenReg]
    · simp [t4, t26, t24, t22, t20, nextAcc, z, x, y, a, b, reduce, BitVec.setWidth_xor,
        registerPC, registerAdvance, reduceCtorEq, writtenReg]
    · refine sameTrans ready.registers (sameTrans (samePC s (address k.entry 6)) ?_)
      refine sameTrans (sameAdvance t6 (address k.entry 10) .x15 x (by simp [EqualScratch])) ?_
      refine sameTrans (sameAdvance t10 (address k.entry 14) .x16 y (by simp [EqualScratch])) ?_
      refine sameTrans (sameAdvance t14 (address k.entry 18) .x15 z (by simp [EqualScratch])) ?_
      refine sameTrans (sameAdvance t18 (address k.entry 20) .x14 nextAcc (by simp [EqualScratch])) ?_
      refine sameTrans (sameAdvance t20 (address k.entry 22) .x10 (address a 1) (by simp [EqualScratch])) ?_
      refine sameTrans (sameAdvance t22 (address k.entry 24) .x11 (address b 1) (by simp [EqualScratch])) ?_
      exact sameTrans (sameAdvance t24 (address k.entry 26) .x12 (count - 1) (by simp [EqualScratch])) (samePC t26 _)

private theorem sameStore (s : RAMMachine) (pc physical value : Address) :
    sameRegisters s (put (patchWord (put s .nextPC pc) physical value) .PC pc) := by
  intro r keep
  have pcNe : r ≠ .PC := fun e => keep (by simp [EqualScratch, e])
  have nextNe : r ≠ .nextPC := fun e => keep (by simp [EqualScratch, e])
  rw [read_put_other _ _ _ _ pcNe, patchedWordRegs, read_put_other _ _ _ _ nextNe]

private theorem memoryStore (s t : RAMMachine) (physical value : Address) (same : s.mem = t.mem) :
    (patchWord s physical value).mem = (patchWord t physical value).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing s t with
  | nil => exact same
  | cons i tail ih =>
    simp only [List.foldl_cons]
    apply ih
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

private theorem auxTrans {s t u : RAMMachine} (a : sameAux s t) (b : sameAux t u) :
    sameAux s u := ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.trans b.2.2.2⟩

private theorem auxPatch (s : RAMMachine) (physical value : Address) :
    sameAux s (patchWord s physical value) := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i tail ih =>
    simp only [List.foldl_cons]
    exact auxTrans (t := patchRAM s (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8))
      ⟨rfl, rfl, rfl, rfl⟩ (ih _)

private structure Outcome (k : Public) (phy : Address → Address) (s t : RAMMachine)
    (b result : Address) : Prop where
  returned : t.regs.get? .PC = some k.resume
  nextPC : t.regs.get? .nextPC = some k.resume
  status : t.regs.get? .x10 = some 0
  src : t.regs.get? .x11 = some b
  count : t.regs.get? .x12 = some 0
  acc : t.regs.get? .x14 = some 0
  first : t.regs.get? .x15 = some 0
  second : t.regs.get? .x16 = some 0
  registers : sameRegisters s t
  aux : sameAux s t
  memory : t.mem = (patchWord s (phy k.output) result).mem

private theorem finish {k map phy f init s i acc}
    (h : Entry k map phy f init) (ready : LoopAt k f init s i 0 acc) :
    ∃ t, Executes s (conclusion k.entry k.output) t ∧
      Outcome k phy init t (address k.b i) (if acc = 0 then 1 else 0) := by
  let g := h.grant
  obtain ⟨loans, held⟩ := g.input
  let phys := phy k.output
  let result : Address := if acc = 0 then 1 else 0
  let t28 := setPCs s (address k.entry 28)
  let t32 := advanceReg t28 (address k.entry 32) .x14 result
  let t34 := put (patchWord (put t32 .nextPC (address k.entry 34)) phys result) .PC (address k.entry 34)
  let t36 := advanceReg t34 (address k.entry 36) .x10 0
  let t38 := advanceReg t36 (address k.entry 38) .x14 0
  let t40 := advanceReg t38 (address k.entry 40) .x15 0
  let t42 := advanceReg t40 (address k.entry 42) .x16 0
  let out := setPCs t42 k.resume
  have f28 : ProtectedFrame f init t28 := frame_trans ready.frame (framePC f s _)
  have f32 : ProtectedFrame f init t32 := frame_trans f28 (frameAdvance f t28 _ .x14 result (by simp [ScratchRegister]))
  have writeBase : ProtectedFrame f init (put t32 .nextPC (address k.entry 34)) :=
    frame_trans f32 (frame_put f t32 .nextPC _ (by simp [ScratchRegister]))
  have written := frame_patchWord f (put t32 .nextPC (address k.entry 34)) phys result g.separate
  have f34 : ProtectedFrame f init t34 :=
    frame_trans (frame_trans writeBase written) (frame_put f _ .PC _ (by simp [ScratchRegister]))
  have f36 : ProtectedFrame f init t36 := frame_trans f34 (frameAdvance f t34 _ .x10 0 (by simp [ScratchRegister]))
  have f38 : ProtectedFrame f init t38 := frame_trans f36 (frameAdvance f t36 _ .x14 0 (by simp [ScratchRegister]))
  have f40 : ProtectedFrame f init t40 := frame_trans f38 (frameAdvance f t38 _ .x15 0 (by simp [ScratchRegister]))
  have f42 : ProtectedFrame f init t42 := frame_trans f40 (frameAdvance f t40 _ .x16 0 (by simp [ScratchRegister]))
  have l4 := fetchFramed g ready.frame 4 (by decide) ready.atPC
  have l28 := fetchFramed g f28 28 (by decide) (read_put _ _ _)
  have l32 := fetchFramed g f32 32 (by decide) (read_put _ _ _)
  have l34 := fetchFramed g f34 34 (by decide) (read_put _ _ _)
  have l36 := fetchFramed g f36 36 (by decide) (read_put _ _ _)
  have l38 := fetchFramed g f38 38 (by decide) (read_put _ _ _)
  have l40 := fetchFramed g f40 40 (by decide) (read_put _ _ _)
  have l42 := fetchFramed g f42 42 (by decide) (read_put _ _ _)
  have regFrame : sameRegisters init out := by
    refine sameTrans ready.registers (sameTrans (samePC s (address k.entry 28)) ?_)
    refine sameTrans (sameAdvance t28 (address k.entry 32) .x14 result (by simp [EqualScratch])) ?_
    refine sameTrans (sameStore t32 (address k.entry 34) phys result) ?_
    refine sameTrans (sameAdvance t34 (address k.entry 36) .x10 0 (by simp [EqualScratch])) ?_
    refine sameTrans (sameAdvance t36 (address k.entry 38) .x14 0 (by simp [EqualScratch])) ?_
    refine sameTrans (sameAdvance t38 (address k.entry 40) .x15 0 (by simp [EqualScratch])) ?_
    exact sameTrans (sameAdvance t40 (address k.entry 42) .x16 0 (by simp [EqualScratch])) (samePC t42 k.resume)
  have t28acc : t28.regs.get? .x14 = some acc := by
    simpa [t28, registerPC, reduceCtorEq] using ready.acc
  have t32out : t32.regs.get? .x13 = some k.output := by
    rw [← sameAdvance t28 (address k.entry 32) .x14 result (by simp [EqualScratch]) .x13 (by simp [EqualScratch]),
      ← samePC s (address k.entry 28) .x13 (by simp [EqualScratch]),
      ← ready.registers .x13 (by simp [EqualScratch])]
    exact h.output
  have t32value : t32.regs.get? .x14 = some result := writtenReg _ _ _ _ (by decide)
  have t42link : t42.regs.get? .x1 = some k.resume := by
    rw [← f42.1 .x1 (by simp [ScratchRegister])]
    exact h.link
  have e4 : fetchedStep.run s = .ok true t28 := by
    simpa [t28, setPCs] using atBranch g ready.frame ready.atPC 0 ready.remaining
  have e28 : fetchedStep.run t28 = .ok true t32 := by
    simpa only [pcAdd k.entry 28 4, t32, advanceReg, result] using
      compareStep map t28 (address k.entry 28) acc l28 t28acc
  have e32 : fetchedStep.run t32 = .ok true t34 := by
    have write := g.stableWord.transport init _ k.output phys writeBase g.outputWrite
    simpa only [pcAdd k.entry 32 2, t34] using
      mappedWrite map t32 (address k.entry 32) k.output phys result l32 t32out t32value held.outputAligned
        (by simpa only [pcAdd k.entry 32 2] using write)
  have e34 : fetchedStep.run t34 = .ok true t36 := by
    simpa only [pcAdd k.entry 34 2, t36, advanceReg] using
      clearRegister map t34 (address k.entry 34) 34 .x10 rfl .status l34
  have e36 : fetchedStep.run t36 = .ok true t38 := by
    simpa only [pcAdd k.entry 36 2, t38, advanceReg] using
      clearRegister map t36 (address k.entry 36) 36 .x14 rfl .acc l36
  have e38 : fetchedStep.run t38 = .ok true t40 := by
    simpa only [pcAdd k.entry 38 2, t40, advanceReg] using
      clearRegister map t38 (address k.entry 38) 38 .x15 rfl .first l38
  have e40 : fetchedStep.run t40 = .ok true t42 := by
    simpa only [pcAdd k.entry 40 2, t42, advanceReg] using
      clearRegister map t40 (address k.entry 40) 40 .x16 rfl .second l40
  have e42 : fetchedStep.run t42 = .ok true out :=
    resumeLink map t42 (address k.entry 42) k.resume l42.atPC t42link l42.aligned g.resumeEven
      l42.misa l42.supervisor l42.machine l42.user l42.image
  refine ⟨out, ?_, ?_⟩
  · apply observedAt l4 (by decide) _ _ rfl rfl e4
    apply observedAt l28 (by decide) _ _ rfl rfl e28
    have seen32 : observe (address k.entry 32) 2 (.STORE (0, .Regidx 14, .Regidx 13, 8)) t32 =
        some (atOffset k.entry 32 2 none (some (k.output, 8))) := by
      simp [observe, atOffset, t32out] <;> rfl
    apply observedAt l32 (by decide) _ _ rfl seen32 e32
    apply observedAt l34 (by decide) _ _ rfl rfl e34
    apply observedAt l36 (by decide) _ _ rfl rfl e36
    apply observedAt l38 (by decide) _ _ rfl rfl e38
    apply observedAt l40 (by decide) _ _ rfl rfl e40
    exact observedAt l42 (by decide) _ _ rfl rfl e42 (.stop _)
  · refine ⟨read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), ?_,
      ?_, ?_, ?_, ?_, ?_, regFrame, auxTrans ready.aux (auxPatch (put t32 .nextPC (address k.entry 34)) phys result),
      memoryStore _ _ _ _ ready.memory⟩
    · simp [out, t42, t40, t38, t36, registerPC, registerAdvance, reduceCtorEq, writtenReg]
    · have afterStore : t34.regs.get? .x11 = s.regs.get? .x11 := by
        simp [t34, t32, t28, patchedWordRegs, read_put_other, registerPC, registerAdvance, reduceCtorEq]
      simpa [out, t42, t40, t38, t36, registerPC, registerAdvance, reduceCtorEq, afterStore] using ready.b
    · have afterStore : t34.regs.get? .x12 = s.regs.get? .x12 := by
        simp [t34, t32, t28, patchedWordRegs, read_put_other, registerPC, registerAdvance, reduceCtorEq]
      simpa [out, t42, t40, t38, t36, registerPC, registerAdvance, reduceCtorEq, afterStore] using ready.remaining
    · simp [out, t42, t40, t38, registerPC, registerAdvance, reduceCtorEq, writtenReg]
    · simp [out, t42, t40, registerPC, registerAdvance, reduceCtorEq, writtenReg]
    · simp [out, t42, registerPC, reduceCtorEq, writtenReg]

private theorem matchedZero (m : ByteMemory) (a b : Address) : matched m a b 0 := by
  intro i bound
  omega

private theorem runLoop {k map phy f init} (h : Entry k map phy f init)
    (s : RAMMachine) (i n : Nat) (count acc : Address) (countEq : count.toNat = n)
    (fit : i+n = k.count) (ready : LoopAt k f init s i count acc) :
    ∃ t, Executes s (loopTrace k.entry (address k.a i) (address k.b i) k.output n) t ∧
      Outcome k phy init t (address k.b (i+n))
        (if acc = 0 ∧ matched map.byteAt (address k.a i) (address k.b i) n then 1 else 0) := by
  classical
  induction n generalizing s i count acc with
  | zero =>
    have zero : count = 0 := BitVec.eq_of_toNat_eq countEq
    subst count
    simpa [loopTrace, matchedZero] using finish h ready
  | succ n ih =>
    have more : count ≠ 0 := by
      intro eq
      simp [eq] at countEq
    have nextCount : (count - 1).toNat = n := by
      rw [BitVec.toNat_sub]
      change (2^64 - 1 + count.toNat) % (2^64) = n
      have limit := count.isLt
      rw [show 2^64 - 1 + count.toNat = 2^64 + n by omega]
      simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    obtain ⟨next, first, readyNext⟩ := oneIteration h.grant ready (by omega) more
    obtain ⟨out, remaining, result⟩ := ih next (i+1) _ _ nextCount (by omega) readyNext
    rw [← pcInc k.a i, ← pcInc k.b i] at remaining
    refine ⟨out, appendRun first remaining, ?_⟩
    have matchMore :
        (reduce acc (map.byteAt (address k.a i)) (map.byteAt (address k.b i)) = 0 ∧
          matched map.byteAt (address k.a (i+1)) (address k.b (i+1)) n) ↔
          acc = 0 ∧ matched map.byteAt (address k.a i) (address k.b i) (n+1) := by
      rw [← pcInc k.a i, ← pcInc k.b i, reduction, matchedNext, and_assoc]
    simpa only [matchMore, show (i+1)+n = i+(n+1) by omega] using result

private theorem loopLength (base a b output : Address) (n : Nat) :
    (loopTrace base a b output n).length = 9*n + 8 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.length_append, ih]
    change 9 + (9*n + 8) = 9*(n+1)+8
    omega

theorem fetchedCall : CallExpected := by
  classical
  intro k map phy f s h
  let count := mappedBytes map k.countPointer 8
  let a := advanceReg s (address k.entry 2) .x12 count
  let t := advanceReg a (address k.entry 4) .x14 0
  obtain ⟨startRun, frame, registers⟩ := initialRun h
  have ready : LoopAt k f s t 0 count 0 := by
    refine ⟨read_put _ _ _, ?_, ?_, ?_, writtenReg _ _ _ _ (by decide), frame, registers, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · simpa [a, t, registerAdvance, reduceCtorEq, address] using h.a
    · simpa [a, t, registerAdvance, reduceCtorEq, address] using h.b
    · simp [a, t, registerAdvance, reduceCtorEq, writtenReg]
  obtain ⟨out, ran, result⟩ := runLoop h t 0 k.count count 0 h.count (by omega) ready
  have rest : Executes t (loopTrace k.entry k.a k.b k.output k.count) out := by
    simpa only [address, BitVec.add_zero] using ran
  have memory : out.mem =
      (patchWord s (phy k.output) (reference map.byteAt k.a k.b k.count).2).mem := by
    simpa [address, reference, spanEquality] using result.memory
  refine ⟨out, appendRun startRun rest, ?_, result.returned, result.nextPC, result.status,
    by simpa using result.src, result.count, result.acc, result.first, result.second,
    result.registers, result.aux, memory⟩
  simp [traceAt, entryTrace, loopLength]

end Quic.Equal.RISCV64
