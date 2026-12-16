import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigPutRISCV64Integer

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address event readAt writeAt)
open Quic.DerIntPut.RISCV64 (Guest r reg view liveByte inStage MachineFrame AddAt BranchAt StoreAt
  stepLoad stepMoveCount stepJump stepJumpHeader stepBranch branchTest)
open Quic.Put24.Contract (Load)

private abbrev IntLoaded := Quic.DerIntPut.RISCV64.Loaded
private abbrev IntRun := Quic.DerIntPut.RISCV64.Executes
private abbrev IntStep := Quic.DerIntPut.RISCV64.fetchedStep
private abbrev IntKey := Quic.DerIntPut.RISCV64.key

private def PreservesPresence (t u : RAMMachine) : Prop :=
  ∀ q : Register, (t.regs.get? q).isSome → (u.regs.get? q).isSome

private theorem presentPut (s : RAMMachine) (r : Register) (v : RegisterType r) :
    PreservesPresence s (put s r v) := by
  intro q h
  by_cases e : q = r
  · subst q; rw [read_put]; rfl
  · rwa [read_put_other _ _ _ _ e]

private theorem presentAdvance (s : RAMMachine) (r : Register) (v : RegisterType r) (pc : Address) :
    PreservesPresence s (Quic.DerIntPut.RISCV64.advance s r v pc) := by
  intro q h
  exact presentPut _ _ _ q (presentPut _ _ _ q (presentPut _ _ _ q h))

private theorem presentPCs (s : RAMMachine) (pc : Address) :
    PreservesPresence s (Quic.DerIntPut.RISCV64.setPCs s pc) := by
  intro q h
  exact presentPut _ _ _ q (presentPut _ _ _ q h)

private theorem presentWord (g : Guest) (s : RAMMachine) (a v pc : Address) :
    PreservesPresence s (Quic.DerIntPut.RISCV64.wordStore g s a v pc) := by
  intro q h
  exact presentPut _ _ _ q (presentPut _ _ _ q h)

private theorem presentByte (g : Guest) (s : RAMMachine) (a : Address) (v : BitVec 8) (pc : Address) :
    PreservesPresence s (Quic.DerIntPut.RISCV64.byteStore g s a v pc) := by
  intro q h
  exact presentPut _ _ _ q (presentPut _ _ _ q h)

private theorem exactStep {s t u : RAMMachine} {e e' : Access}
    (step : IntStep.run s = .ok (some e) t) (check : IntRun [e'] s u) : t = u := by
  cases check with
  | next _ now tail =>
    cases tail
    exact (EStateM.Result.ok.inj (step.symm.trans now)).2

private theorem exactAccess {l g s t j w ins e e'} (h : IntLoaded l g)
    (fr : ResidentFrame g.footprint g.machine s)
    (site : j ∈ Quic.DerIntPut.RISCV64.sites)
    (pc : s.regs.get? .PC = some (address l.actualEntry j))
    (enc : Quic.DerIntPut.RISCV64.expandedAt j = some (w, ins))
    (seen : (Quic.DerIntPut.RISCV64.observed ins).run s = .ok e' s)
    (step : IntStep.run s = .ok (some e) t) : e = e' := by
  have dec := Quic.DerIntPut.RISCV64.decodedSite h fr site pc
  rw [enc] at dec
  change Quic.DerIntPut.RISCV64.fetchedStep.run s = _ at step
  simp only [Quic.DerIntPut.RISCV64.fetchedStep, run_bind, dec, seen] at step
  generalize (retireDecoded Quic.DerIntPut.RISCV64.scalar w ins).run s = result at step
  cases result with
  | error => cases step
  | ok success after =>
    cases success <;> simp only [Bool.false_eq_true, if_false, if_true, run_pure] at step
    · cases step
    · exact Option.some.inj (EStateM.Result.ok.inj step).1.symm

private def ReadShape (p : Quic.DerIntPut.Public) (e : Access) : Prop :=
  e.read = none ∨ ∃ i < 32, e.read = some (address p.src i, 1)

private def WriteShape (p : Quic.DerIntPut.Public) (e : Access) : Prop :=
  e.write = none ∨ (∃ i < 35, e.write = some (address p.dst i, 1)) ∨ e.write = some (p.written, 8)

private theorem traceShapes (p : Quic.DerIntPut.Public) (hk : p.skip < 32)
    (e : Access) (he : e ∈ Quic.DerIntPut.traceRV p) : ReadShape p e ∧ WriteShape p e := by
  open Quic.DerIntPut in
  have plain (s : List Nat) (m : e ∈ sites p.entry s) : ReadShape p e ∧ WriteShape p e := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp m
    exact ⟨.inl rfl, .inl rfl⟩
  have reads (j i : Nat) (hi : i < 32) (eq : e = readAt p.entry j (address p.src i) 1) :
      ReadShape p e ∧ WriteShape p e := eq ▸ ⟨.inr ⟨i, hi, rfl⟩, .inl rfl⟩
  have writes (j i : Nat) (hi : i < 35) (eq : e = writeAt p.entry j (address p.dst i) 1) :
      ReadShape p e ∧ WriteShape p e := eq ▸ ⟨.inl rfl, .inr (.inl ⟨i, hi, rfl⟩)⟩
  rw [Quic.DerIntPut.RISCV64.traceParts] at he
  simp only [List.mem_append] at he
  rcases he with (((((start | trim) | last) | hdr) | copy) | ret)
  · exact plain _ start
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp trim
    simp only [Quic.DerIntPut.RISCV64.trimStepTrace, List.mem_cons] at hm
    rcases hm with hm | hm
    · exact reads 6 i (by have := List.mem_range.mp hi; omega) hm
    · exact plain _ hm
  · simp only [Quic.DerIntPut.RISCV64.scanExitTrace, List.mem_cons] at last
    rcases last with atRead | tests
    · exact reads 6 p.skip hk atRead
    · by_cases h : p.skip = 31
      · simp only [h, if_true, List.append_nil] at tests
        exact plain _ tests
      · simp only [h, if_false] at tests
        exact plain _ tests
  · simp only [Quic.DerIntPut.RISCV64.headerTrace, List.mem_append] at hdr
    rcases hdr with (((tag | init) | pad) | length)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tag
      rcases tag with rfl | tag
      · exact ⟨.inl rfl, .inl rfl⟩
      · exact writes 24 0 (by decide) tag
    · exact plain _ init
    · by_cases sign : p.pad = true
      · simp only [sign, if_true, List.mem_cons, List.not_mem_nil, or_false] at pad
        rcases pad with pad | rfl | pad | rfl | rfl
        · exact writes 38 2 (by decide) pad
        · exact ⟨.inl rfl, .inl rfl⟩
        · exact writes 44 1 (by decide) pad
        · exact ⟨.inl rfl, .inl rfl⟩
        · exact ⟨.inl rfl, .inl rfl⟩
      · simp [sign] at pad
        rcases pad with pad | rfl
        · exact writes 52 1 (by decide) pad
        · exact ⟨.inl rfl, .inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at length
      rcases length with rfl | rfl
      · exact ⟨.inl rfl, .inl rfl⟩
      · exact ⟨.inl rfl, .inr (.inr rfl)⟩
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp copy
    have hb := List.mem_range.mp hi
    have hp := Quic.DerIntPut.RISCV64.prefixSize_bound p
    simp only [Quic.DerIntPut.RISCV64.copyStepTrace, List.cons_append, List.nil_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm
    · exact reads 62 (p.skip + i) (by omega) hm
    · exact writes 66 (p.prefixSize + i) (by omega) hm
    · exact plain _ hm
  · exact plain _ ret



private theorem keepLoad {l g s t i e} (h : IntLoaded l g) (f : MachineFrame g s)
    (which : i = 6 ∨ i = 62) (pc : s.regs.get? .PC = some (address l.actualEntry i))
    (p : s.regs.get? .x10 = some (reg s .x10)) (step : IntStep.run s = .ok (some e) t)
    (shape : ReadShape (IntKey l g) e) : PreservesPresence s t ∧ MachineFrame g t := by
  have ptr : (rX_bits (r 10)).run s = .ok (reg s .x10) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ p]
  have seen := readObserve (imm := 0) (dst := r 14) (unsigned := true) (width := 1) pc ptr
  have zero : sign_extend (m := 64) (0 : BitVec 12) = 0 := rfl
  rw [zero, show (0 : Address) = 0#64 from rfl, BitVec.add_zero] at seen
  have site : i ∈ Quic.DerIntPut.RISCV64.sites := by rcases which with rfl | rfl <;> decide
  have enc : Quic.DerIntPut.RISCV64.expandedAt i = some (4, .LOAD (0, r 10, r 14, true, 1)) := by
    rcases which with rfl | rfl <;> rfl
  rw [exactAccess h f.1 site pc enc seen step] at shape
  rcases shape with bad | ⟨j, hj, eq⟩
  · cases bad
  · have addressEq : reg s .x10 = address (IntKey l g).src j := congrArg Prod.fst (Option.some.inj eq)
    have checked := stepLoad h hj which f.1 pc (p.trans (congrArg some addressEq))
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩

private theorem keepByte {l g s t i e imm rs} (h : IntLoaded l g) (f : MachineFrame g s)
    (which : StoreAt i imm rs) (pc : s.regs.get? .PC = some (address l.actualEntry i))
    (pointer : s.regs.get? .x11 = some (reg s .x11))
    (v : Address) (value : ∀ next, (rX_bits (r rs)).run (put s .nextPC next) = .ok v (put s .nextPC next))
    (step : IntStep.run s = .ok (some e) t) (shape : WriteShape (IntKey l g) e) :
    PreservesPresence s t ∧ MachineFrame g t := by
  have ptr : (rX_bits (r 11)).run s = .ok (reg s .x11) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ pointer]
  have seen := writeObserve (imm := imm) (src := r rs) (width := 1) pc ptr
  have site : i ∈ Quic.DerIntPut.RISCV64.sites := by cases which <;> decide
  have enc : Quic.DerIntPut.RISCV64.expandedAt i = some (4, .STORE (imm, r rs, r 11, 1)) := by
    cases which <;> rfl
  rw [exactAccess h f.1 site pc enc seen step] at shape
  rcases shape with bad | ⟨j, hj, eq⟩ | bad
  · cases bad
  · have addressEq : reg s .x11 + sign_extend (m := 64) imm = address (IntKey l g).dst j :=
      congrArg Prod.fst (Option.some.inj eq)
    have checked := Quic.DerIntPut.RISCV64.stepStoreByte h which hj f.1 pc _ v pointer value addressEq
    rw [exactStep step checked]
    exact ⟨presentByte _ _ _ _ _, f.storeByte h _
      (.inl (Quic.DerIntPut.contains_address h.geometry.destinationValid hj)) _ _⟩
  · have contradiction : (1 : Nat) = 8 := congrArg Prod.snd (Option.some.inj bad)
    cases contradiction

private theorem keepWord {l g s t e} (h : IntLoaded l g) (f : MachineFrame g s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 60))
    (ptr : s.regs.get? .x12 = some (reg s .x12)) (val : s.regs.get? .x15 = some (reg s .x15))
    (step : IntStep.run s = .ok (some e) t) (shape : WriteShape (IntKey l g) e) :
    PreservesPresence s t ∧ MachineFrame g t := by
  have rp : (rX_bits (r 12)).run s = .ok (reg s .x12) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have seen := writeObserve (imm := 0) (src := r 15) (width := 8) pc rp
  have zero : sign_extend (m := 64) (0 : BitVec 12) = 0 := rfl
  rw [zero, show (0 : Address) = 0#64 from rfl, BitVec.add_zero] at seen
  rw [exactAccess h f.1 (by decide : 60 ∈ Quic.DerIntPut.RISCV64.sites) pc rfl seen step] at shape
  rcases shape with bad | ⟨j, hj, bad⟩ | eq
  · cases bad
  · have contradiction : (8 : Nat) = 1 := congrArg Prod.snd (Option.some.inj bad)
    cases contradiction
  · have addressEq : reg s .x12 = (IntKey l g).written := congrArg Prod.fst (Option.some.inj eq)
    have checked := Quic.DerIntPut.RISCV64.stepStoreWord h (reg s .x15) f.1 pc (ptr.trans (congrArg some addressEq)) val
    rw [exactStep step checked]
    exact ⟨presentWord _ _ _ _ _, f.storeWord h _ _⟩

private theorem keepStep {l g s t e} (h : IntLoaded l g)
    (f : MachineFrame g s) (present : PreservesPresence g.machine s)
    (member : e ∈ Quic.DerIntPut.traceRV (IntKey l g))
    (atPC : s.regs.get? .PC = some e.pc) (step : IntStep.run s = .ok (some e) t) :
    PreservesPresence s t ∧ MachineFrame g t := by
  have limit := Quic.DerIntPut.RISCV64.sourceBound l g
  have shape := traceShapes _ limit e member
  have safe := Quic.DerIntPut.RISCV64.traceSafe _ h.geometry limit e member
  obtain ⟨j, site, pcEq⟩ := List.mem_map.mp safe.2.2.2
  change address l.actualEntry j = e.pc at pcEq
  rw [← pcEq] at atPC
  have read0 (next : Address) : (rX_bits (r 0)).run (put s .nextPC next) =
      .ok 0 (put s .nextPC next) := rfl
  have reg10 := activeReg .x10 (present .x10 (h.registers .x10 (by decide)))
  have read10 (next : Address) : (rX_bits (r 10)).run (put s .nextPC next) =
      .ok (reg s .x10) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x10 _ (inStage _ _ _ _ (by decide) reg10)]
  have reg11 := activeReg .x11 (present .x11 (h.registers .x11 (by decide)))
  have read11 (next : Address) : (rX_bits (r 11)).run (put s .nextPC next) =
      .ok (reg s .x11) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x11 _ (inStage _ _ _ _ (by decide) reg11)]
  have reg12 := activeReg .x12 (present .x12 (h.registers .x12 (by decide)))
  have read12 (next : Address) : (rX_bits (r 12)).run (put s .nextPC next) =
      .ok (reg s .x12) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x12 _ (inStage _ _ _ _ (by decide) reg12)]
  have reg13 := activeReg .x13 (present .x13 (h.registers .x13 (by decide)))
  have read13 (next : Address) : (rX_bits (r 13)).run (put s .nextPC next) =
      .ok (reg s .x13) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x13 _ (inStage _ _ _ _ (by decide) reg13)]
  have reg14 := activeReg .x14 (present .x14 (h.registers .x14 (by decide)))
  have read14 (next : Address) : (rX_bits (r 14)).run (put s .nextPC next) =
      .ok (reg s .x14) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x14 _ (inStage _ _ _ _ (by decide) reg14)]
  have reg15 := activeReg .x15 (present .x15 (h.registers .x15 (by decide)))
  have read15 (next : Address) : (rX_bits (r 15)).run (put s .nextPC next) =
      .ok (reg s .x15) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x15 _ (inStage _ _ _ _ (by decide) reg15)]
  have reg16 := activeReg .x16 (present .x16 (h.registers .x16 (by decide)))
  have read16 (next : Address) : (rX_bits (r 16)).run (put s .nextPC next) =
      .ok (reg s .x16) (put s .nextPC next) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x16 _ (inStage _ _ _ _ (by decide) reg16)]
  simp only [Quic.DerIntPut.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.init rfl f.1 atPC 0 (read0 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.one rfl f.1 atPC 0 (read0 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · exact keepLoad h f (.inl rfl) atPC reg10 step shape.1
  · have checked := stepBranch h BranchAt.last f.1 atPC (reg s .x13) (reg s .x16) read13 read16
    rw [exactStep step checked]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · have checked := stepBranch h BranchAt.nonzero f.1 atPC (reg s .x14) 0 read14 read0
    rw [exactStep step checked]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.trimPtr rfl f.1 atPC (reg s .x10) (read10 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.trimCnt rfl f.1 atPC (reg s .x13) (read13 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · rw [exactStep step (Quic.DerIntPut.RISCV64.stepJump h f.1 atPC)]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.tag rfl f.1 atPC 0 (read0 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · exact keepByte h f StoreAt.tag atPC reg11 (reg s .x15) read15 step shape.2
  · have checked := stepMoveCount h f.1 atPC (reg s .x13) reg13
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.high rfl f.1 atPC 0 (read0 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := stepBranch h BranchAt.sign f.1 atPC (reg s .x14) (reg s .x16) read14 read16
    rw [exactStep step checked]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · exact keepByte h f StoreAt.pad atPC reg11 0 read0 step shape.2
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.pad rfl f.1 atPC (reg s .x15) (read15 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · exact keepByte h f StoreAt.paddedLength atPC reg11 (reg s .x15) read15 step shape.2
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.offset3 rfl f.1 atPC (reg s .x11) (read11 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · rw [exactStep step (Quic.DerIntPut.RISCV64.stepJumpHeader h f.1 atPC)]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · exact keepByte h f StoreAt.length atPC reg11 (reg s .x15) read15 step shape.2
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.offset2 rfl f.1 atPC (reg s .x11) (read11 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.total rfl f.1 atPC (reg s .x15) (read15 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · exact keepWord h f atPC reg12 reg15 step shape.2
  · exact keepLoad h f (.inr rfl) atPC reg10 step shape.1
  · exact keepByte h f StoreAt.copy atPC reg11 (reg s .x14) read14 step shape.2
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.copySrc rfl f.1 atPC (reg s .x10) (read10 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.copyDst rfl f.1 atPC (reg s .x11) (read11 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.copyCnt rfl f.1 atPC (reg s .x13) (read13 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · have checked := stepBranch h BranchAt.copy f.1 atPC (reg s .x13) 0 read13 read0
    rw [exactStep step checked]
    exact ⟨presentPCs _ _, f.pcs _⟩
  · have checked := Quic.DerIntPut.RISCV64.stepAdd h AddAt.result rfl f.1 atPC 0 (read0 _)
    rw [exactStep step checked]
    exact ⟨presentAdvance _ _ _ _, f.advance _ _ _ (by simp [ScratchRegister])⟩
  · rw [exactStep step (Quic.DerIntPut.RISCV64.stepReturn h f.1 atPC)]
    exact ⟨presentPCs _ _, f.pcs _⟩

/-- Reuse the checked integer transitions to show that its run cannot remove
architectural register entries. The return frame alone does not track this. -/
theorem integerPresence {l g t es} (h : IntLoaded l g)
    (run : IntRun es g.machine t) (events : ∀ e ∈ es, e ∈ Quic.DerIntPut.traceRV (IntKey l g)) :
    PreservesPresence g.machine t := by
  have all {s u : RAMMachine} {xs : List Access} (r : IntRun xs s u) :
      MachineFrame g s → PreservesPresence g.machine s →
      (∀ e ∈ xs, e ∈ Quic.DerIntPut.traceRV (IntKey l g)) → PreservesPresence g.machine u := by
    induction r with
    | stop => intro _ live _; exact live
    | next pc step _ ih =>
      intro f live rest
      obtain ⟨after, fr⟩ := keepStep h f live (rest _ (.head _)) pc step
      exact ih fr (fun q hq => after q (live q hq)) (fun e he => rest e (.tail _ he))
  exact all run (.refl _) (fun _ hq => hq) events

end Quic.DerSigPut.RISCV64
