import Models.QuicDetectLossX86_64
import Proofs.QuicDetectLossArithmetic

namespace Quic.DetectLoss.X86_64

open X86
open Expected (MachineEvent Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private theorem fetchAt (base : Word) (s : Cpu) (off : Nat) (i : Instr)
    (small : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (decoded : decode (Artifact.x86Image.drop off) = some i) :
    fetch base s = some i := by
  rw [fetch, loaded, pc]
  have cancel : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The exact x86 pending-deadline guard sends arithmetic overflow back to the scan. -/
theorem pending_guard (base : Word) (s : Cpu)
    (live : s.ms = none)
    (pc : s.rip = base + 417)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (back : canonical (base + 291) = true) :
    ∃ t, Fetched base s [.fetch (base + 417) 3, .fetch (base + 420) 6] t ∧
      t.rip = (if 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat then base + 291 else base + 426) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with r8 := s.regs.r8 + s.regs.r13 } := by
  let a : Cpu := { s with
    rip := base + 420
    flags := Flags.add .q s.regs.r8 s.regs.r13 s.flags
    regs := { s.regs with r8 := s.regs.r8 + s.regs.r13 } }
  let t : Cpu := { a with rip := if 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat
                      then base + 291 else base + 426 }
  let iadd : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r13), 3⟩
  let ijb : Instr := ⟨.jcc .b (-135), 6⟩
  have fadd : fetch base s = some iadd :=
    fetchAt base s 417 iadd (by decide) pc loaded (by decide +kernel)
  have fjb : fetch base a = some ijb :=
    fetchAt base a 420 ijb (by decide) rfl loaded (by decide +kernel)
  have executeAdd : step iadd s = a := by
    have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [iadd, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.addResult, Size.mask,
      ones, BitVec.add_assoc]
  have cf : a.flags.cf = decide (2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat) := by
    simp [a, Flags.add, Flags.addCF, Value.uval, Size.bits]
  have executeJump : step ijb a = t := by
    have aLive : a.ms = none := live
    have target : a.rip + 6 + (-135 : Word) = base + 291 := by
      change base + 420 + 6 + (-135 : Word) = _
      bv_omega
    by_cases h : 2^64 ≤ s.regs.r8.toNat + s.regs.r13.toNat
    · have test : Cc.eval .b a.flags = true := by simp [Cc.eval, cf, h]
      simp [ijb, step, Cpu.stopped, aLive, Op.lockIllegal, test, Cpu.setRipChecked, t, h]
      have normalized : a.rip + 6#64 + 18446744073709551481#64 = base + 291#64 := target
      rw [normalized, show canonical (base + 291#64) = true from back, if_pos rfl]
    · have test : Cc.eval .b a.flags = false := by simp [Cc.eval, cf, h]
      simp [ijb, step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip, t, a, h, BitVec.add_assoc]
  have tail : Fetched base a (observe a ijb ++ []) t :=
    Fetched.next live fjb (by rw [executeJump]; exact .done t)
  have fetched : Fetched base s (observe s iadd ++ (observe a ijb ++ [])) t :=
    Fetched.next live fadd (by rw [executeAdd]; exact tail)
  exact ⟨t, by simpa [observe, a, iadd, ijb, pc] using fetched, rfl, live, rfl, rfl⟩

/-- With packet numbers loaded and ordered by the eligibility test, the linked
SUB/CMP/JAE goes to the loss path exactly at or above distance three. -/
theorem packet_number_gate (base : Word) (s : Cpu)
    (live : s.ms = none)
    (pc : s.rip = base + 395)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (targetCanonical : canonical (base + 447) = true)
    (ordered : s.regs.rdx.toNat ≤ s.regs.r9.toNat) :
    ∃ t, Fetched base s [.fetch (base + 395) 3, .fetch (base + 398) 4, .fetch (base + 402) 2] t ∧
      t.rip = (if s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat then base + 447 else base + 404) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with r9 := s.regs.r9 - s.regs.rdx } := by
  let distance := s.regs.r9 - s.regs.rdx
  let lost := s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat
  let a : Cpu := { s with
    rip := base + 398
    flags := Flags.sub .q s.regs.r9 s.regs.rdx s.flags
    regs := { s.regs with r9 := distance } }
  let b : Cpu := { a with rip := base + 402, flags := Flags.sub .q distance 3 a.flags }
  let t : Cpu := { b with rip := if lost then base + 447 else base + 404 }
  let isub : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩
  let icmp : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm 3), 4⟩
  let ijae : Instr := ⟨.jcc .ae 43, 2⟩
  have fsub : fetch base s = some isub :=
    fetchAt base s 395 isub (by decide) pc loaded (by decide +kernel)
  have fcmp : fetch base a = some icmp :=
    fetchAt base a 398 icmp (by decide) rfl loaded (by decide +kernel)
  have fjae : fetch base b = some ijae :=
    fetchAt base b 402 ijae (by decide) rfl loaded (by decide +kernel)
  have nosub : distance.toNat = s.regs.r9.toNat - s.regs.rdx.toNat :=
    BitVec.toNat_sub_of_le ordered
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have executeSub : step isub s = a := by
    simp [isub, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.subResult, Size.mask,
      ones, distance, BitVec.add_assoc]
  have executeCmp : step icmp a = b := by
    simp [icmp, a, b, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc,
      Size.mask, ones, BitVec.add_assoc]
  have cf : b.flags.cf = decide (distance.toNat < 3) := by
    simp [b, Flags.sub, Flags.subCF, Value.uval]
  have executeJump : step ijae b = t := by
    have bLive : b.ms = none := live
    have target : b.rip + 2#64 + 43#64 = base + 447#64 := by
      change base + 402 + 2#64 + 43#64 = _
      bv_omega
    by_cases h : lost
    · have h' : ¬distance.toNat < 3 := by
        dsimp only [lost] at h
        omega
      have test : Cc.eval .ae b.flags = true := by simp [Cc.eval, cf, h']
      simp [ijae, step, Cpu.stopped, bLive, Op.lockIllegal, test, Cpu.setRipChecked, t,
        h]
      rw [target, show canonical (base + 447#64) = true from targetCanonical, if_pos rfl]
    · have h' : distance.toNat < 3 := by
        dsimp only [lost] at h
        omega
      have test : Cc.eval .ae b.flags = false := by simp [Cc.eval, cf, h']
      simp [ijae, step, Cpu.stopped, bLive, Op.lockIllegal, test, Cpu.setRip, t, h]
      simp [b, BitVec.add_assoc]
  have tail : Fetched base b (observe b ijae ++ []) t :=
    Fetched.next live fjae (by rw [executeJump]; exact .done t)
  have mid : Fetched base a (observe a icmp ++ (observe b ijae ++ [])) t :=
    Fetched.next live fcmp (by rw [executeCmp]; exact tail)
  have fetched : Fetched base s (observe s isub ++ (observe a icmp ++ (observe b ijae ++ []))) t :=
    Fetched.next live fsub (by rw [executeSub]; exact mid)
  exact ⟨t, by simpa [observe, a, b, isub, icmp, ijae, pc] using fetched, rfl, live, rfl, rfl⟩

private theorem comparisonCarry (a b : Word) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

private theorem comparisonZero (a b : Word) (flags : Flags) :
    (Flags.sub .q a b flags).zf = (a == b) := by
  have ones (x : Word) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, ones]
  have zero : a - b = 0#64 ↔ a = b := by bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa using zero

/-- With the stack cutoff word available, the linked x86-64 age classifier
branches on the sentinel before applying the inclusive age threshold. -/
theorem cutoff_gate (base : Word) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 404)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (pendingCanonical : canonical (base + 417) = true)
    (lostCanonical : canonical (base + 447) = true) :
    let cutoff := s.mem.readSize .q s.regs.rsp
    ∃ t, Fetched base s
      ([.fetch (base + 404) 5, .read s.regs.rsp 8, .fetch (base + 409) 2] ++
      if cutoff = -1 then [] else
        [.fetch (base + 411) 4, .read s.regs.rsp 8, .fetch (base + 415) 2]) t ∧
      t.rip = (if cutoff ≠ -1 ∧ s.regs.r8.toNat ≤ cutoff.toNat then base + 447 else base + 417) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  let cutoff := s.mem.readSize .q s.regs.rsp
  let a := { s with rip := base + 409, flags := Flags.sub .q cutoff (-1) s.flags }
  let b := { a with rip := base + 411 }
  let c := { b with rip := base + 415, flags := Flags.sub .q s.regs.r8 cutoff a.flags }
  let first : Instr := ⟨.bin .cmp .q (.mem { base := some .rsp }) (.imm (-1)), 5⟩
  let skip : Instr := ⟨.jcc .e 6, 2⟩
  let age : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsp }), 4⟩
  let branch : Instr := ⟨.jcc .be 30, 2⟩
  have fFirst : fetch base s = some first :=
    fetchAt base s 404 first (by decide) pc loaded (by decide +kernel)
  have fSkip : fetch base a = some skip :=
    fetchAt base a 409 skip (by decide) rfl loaded (by decide +kernel)
  have fAge : fetch base b = some age :=
    fetchAt base b 411 age (by decide) rfl loaded (by decide +kernel)
  have fBranch : fetch base c = some branch :=
    fetchAt base c 415 branch (by decide) rfl loaded (by decide +kernel)
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have eFirst : step first s = a := by
    simp [first, a, cutoff, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have eAge : step age b = c := by
    simp [age, c, b, a, cutoff, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have firstTwo {trail t} (rest : Fetched base (step skip a) trail t) :
      Fetched base s
        ([.fetch (base + 404) 5, .read s.regs.rsp 8, .fetch (base + 409) 2] ++ trail) t := by
    have next : Fetched base a (observe a skip ++ trail) t :=
      Fetched.next live fSkip rest
    have head : Fetched base s (observe s first ++ (observe a skip ++ trail)) t :=
      Fetched.next live fFirst (by rw [eFirst]; exact next)
    simpa [observe, first, skip, pc, a, Ea.addr, Ea.offset, Cpu.getReg, Regs.get] using head
  have testSkip : Cc.eval .e a.flags = (cutoff == -1) := comparisonZero _ _ _
  by_cases absent : cutoff = -1
  · let t := { a with rip := base + 417 }
    have branchTaken : Cc.eval .e a.flags = true := by simp [testSkip, absent]
    have execute : step skip a = t := by
      have aLive : a.ms = none := live
      have target : a.rip + 2#64 + 6#64 = base + 417#64 := by
        change base + 409 + 2#64 + 6#64 = _
        bv_omega
      simp [skip, step, Cpu.stopped, aLive, Op.lockIllegal, branchTaken, Cpu.setRipChecked, t]
      rw [target, show canonical (base + 417#64) = true from pendingCanonical, if_pos rfl]
    refine ⟨t, ?_, ?_, live, rfl, rfl⟩
    · have run := firstTwo (t := t) (trail := []) (execute.symm ▸ Fetched.done t)
      have h : s.mem.readSize .q s.regs.rsp = -1 := absent
      simpa only [if_pos h] using run
    · change t.rip = (if cutoff ≠ -1 ∧ s.regs.r8.toNat ≤ cutoff.toNat then _ else _)
      rw [if_neg (fun h => h.1 absent)]
  · have branchNotTaken : Cc.eval .e a.flags = false := by
      exact testSkip.trans (by simpa only [beq_eq_false_iff_ne] using absent)
    have executeSkip : step skip a = b := by
      have aLive : a.ms = none := live
      simp [skip, step, Cpu.stopped, aLive, Op.lockIllegal, branchNotTaken, Cpu.setRip]
      simp [a, b, live, BitVec.add_assoc]
    let t := { c with rip := if s.regs.r8.toNat ≤ cutoff.toNat then base + 447 else base + 417 }
    have testAge : Cc.eval .be c.flags = decide (s.regs.r8.toNat ≤ cutoff.toNat) := by
      change ((Flags.sub .q s.regs.r8 cutoff a.flags).cf ||
        (Flags.sub .q s.regs.r8 cutoff a.flags).zf) = _
      rw [comparisonCarry, comparisonZero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      rw [BitVec.toNat_eq (x := s.regs.r8)]
      omega
    have executeAgeBranch : step branch c = t := by
      have cLive : c.ms = none := live
      by_cases old : s.regs.r8.toNat ≤ cutoff.toNat
      · have yes := testAge.trans (decide_eq_true old)
        have target : c.rip + 2#64 + 30#64 = base + 447#64 := by
          change base + 415 + 2#64 + 30#64 = _
          bv_omega
        simp [branch, step, Cpu.stopped, cLive, Op.lockIllegal, yes, Cpu.setRipChecked, t, old]
        rw [target, show canonical (base + 447#64) = true from lostCanonical, if_pos rfl]
      · have no := testAge.trans (decide_eq_false old)
        simp [branch, step, Cpu.stopped, cLive, Op.lockIllegal, no, Cpu.setRip, t, old]
        simp [c, BitVec.add_assoc]
    have tail : Fetched base c (observe c branch ++ []) t :=
      Fetched.next live fBranch (by rw [executeAgeBranch]; exact .done t)
    have suffix : Fetched base b (observe b age ++ (observe c branch ++ [])) t :=
      Fetched.next live fAge (by rw [eAge]; exact tail)
    have observed : Fetched base b
        [.fetch (base + 411) 4, .read s.regs.rsp 8, .fetch (base + 415) 2] t := by
      simpa [observe, b, a, c, age, branch, Ea.addr, Ea.offset, Cpu.getReg, Regs.get] using suffix
    refine ⟨t, ?_, ?_, live, rfl, rfl⟩
    · have run := firstTwo (t := t) (trail := [.fetch (base + 411) 4, .read s.regs.rsp 8,
        .fetch (base + 415) 2]) (executeSkip.symm ▸ observed)
      have h : s.mem.readSize .q s.regs.rsp ≠ -1 := absent
      simpa only [if_neg h] using run
    · change (if s.regs.r8.toNat ≤ cutoff.toNat then _ else _) =
        (if cutoff ≠ -1 ∧ s.regs.r8.toNat ≤ cutoff.toNat then _ else _)
      simp only [absent, ne_eq, not_false_eq_true, true_and]

/-- Fetched x86-64 packet and age classification with exact stack-read
observations and unchanged memory. -/
theorem classifier (base : Word) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 395)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (pendingCanonical : canonical (base + 417) = true)
    (lostCanonical : canonical (base + 447) = true)
    (ordered : s.regs.rdx.toNat ≤ s.regs.r9.toNat) :
    let cutoff := s.mem.readSize .q s.regs.rsp
    let packetThreshold := s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat
    ∃ t, Fetched base s
      ([.fetch (base + 395) 3, .fetch (base + 398) 4, .fetch (base + 402) 2] ++
      if packetThreshold then [] else
        ([.fetch (base + 404) 5, .read s.regs.rsp 8, .fetch (base + 409) 2] ++
        if cutoff = -1 then [] else
          [.fetch (base + 411) 4, .read s.regs.rsp 8, .fetch (base + 415) 2])) t ∧
      t.rip = (if packetThreshold ∨ cutoff ≠ -1 ∧ s.regs.r8.toNat ≤ cutoff.toNat
        then base + 447 else base + 417) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with r9 := s.regs.r9 - s.regs.rdx } := by
  dsimp only
  obtain ⟨u, entry, next, active, intact, regs⟩ :=
    packet_number_gate base s live pc loaded lostCanonical ordered
  by_cases packets : s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat
  · refine ⟨u, ?_, ?_, active, intact, regs⟩
    · simpa only [if_pos packets, List.append_nil] using entry
    · simpa only [packets, true_or, if_true] using next
  · have uPC : u.rip = base + 404 := by simpa only [if_neg packets] using next
    obtain ⟨t, age, target, running, memory, finalRegs⟩ :=
      cutoff_gate base u active uPC (intact.symm ▸ loaded) pendingCanonical lostCanonical
    have stack : u.regs.rsp = s.regs.rsp := by rw [regs]
    have time : u.regs.r8 = s.regs.r8 := by rw [regs]
    have compose (a b : Cpu) (x y : List MachineEvent)
        (head : Fetched base a x b) (tail : Fetched base b y t) :
        Fetched base a (x ++ y) t := by
      induction head with
      | done => exact tail
      | next active fetch _ ih =>
        rw [List.append_assoc]
        exact .next active fetch (ih tail)
    refine ⟨t, ?_, ?_, running, memory.trans intact, finalRegs.trans regs⟩
    · simpa only [if_neg packets, intact, stack] using compose s u _ _ entry age
    · simpa only [packets, false_or, intact, stack, time] using target

/-- The fetched threshold path matches the RFC when the cutoff is supplied by
the checked word calculation. -/
theorem classifier_rfc (base : Word) (s : Cpu) (now latest smooth : Word)
    (live : s.ms = none) (pc : s.rip = base + 395)
    (loaded : memoryImage base s.mem = Artifact.x86Image)
    (pendingCanonical : canonical (base + 417) = true)
    (lostCanonical : canonical (base + 447) = true)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : s.mem.readSize .q s.regs.rsp = wordCutoff now (wordDelay latest smooth))
    (ordered : s.regs.rdx.toNat ≤ s.regs.r9.toNat) :
    let cutoff := s.mem.readSize .q s.regs.rsp
    let packetThreshold := s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat
    ∃ t, Fetched base s
      ([.fetch (base + 395) 3, .fetch (base + 398) 4, .fetch (base + 402) 2] ++
      if packetThreshold then [] else
        ([.fetch (base + 404) 5, .read s.regs.rsp 8, .fetch (base + 409) 2] ++
        if cutoff = -1 then [] else
          [.fetch (base + 411) 4, .read s.regs.rsp 8, .fetch (base + 415) 2])) t ∧
      t.rip = (if ThresholdLoss now.toNat latest.toNat smooth.toNat s.regs.r9.toNat
        ⟨0, s.regs.rdx.toNat, s.regs.r8.toNat, false, false⟩
        then base + 447 else base + 417) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = { s.regs with r9 := s.regs.r9 - s.regs.rdx } := by
  dsimp only
  have threshold := word_classifier_threshold now latest smooth s.regs.r9 s.regs.rdx s.regs.r8 finiteNow
  dsimp only at threshold
  rw [← cutoffReady] at threshold
  have equivalence :
      (s.regs.rdx.toNat + 3 ≤ s.regs.r9.toNat ∨ s.mem.readSize .q s.regs.rsp ≠ -1 ∧
        s.regs.r8.toNat ≤ (s.mem.readSize .q s.regs.rsp).toNat) ↔ _ := threshold
  obtain ⟨t, trace, target, active, memory, regs⟩ :=
    classifier base s live pc loaded pendingCanonical lostCanonical ordered
  exact ⟨t, trace, by simpa only [equivalence] using target, active, memory, regs⟩

end Quic.DetectLoss.X86_64
