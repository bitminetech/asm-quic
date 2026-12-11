import Models.QuicDetectLossLinkedRISCV64
import Proofs.QuicDetectLossRISCV64Classifier

noncomputable section

namespace Quic.DetectLoss.RISCV64.Linked

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Expected (MachineEvent Word)

set_option maxErrors 3
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem observationWidths :
    ((RISCV64.offsets.filter (· < 424)).all fun off =>
      decide (off ∈ offsets) && (RISCV64.width off == width off)) = true := by
  decide +kernel

private theorem observeAgreement (base : Word) (s : RAMMachine) (pc : Word)
    (atPC : s.regs.get? .PC = some pc)
    (inside : (pc - base).toNat < 424) (site : (pc - base).toNat ∈ RISCV64.offsets) :
    observe base s = RISCV64.observe base s := by
  let off := (pc - base).toNat
  have yes : off ∈ RISCV64.offsets.filter (· < 424) := List.mem_filter.mpr ⟨site, decide_eq_true inside⟩
  have known := Bool.and_eq_true_iff.mp (List.all_eq_true.mp observationWidths off yes)
  have newSite : (pc - base).toNat ∈ offsets := of_decide_eq_true known.1
  have widthEq : RISCV64.width (pc - base).toNat = width (pc - base).toNat := beq_iff_eq.mp known.2
  unfold observe RISCV64.observe
  simp only [bind, Option.bind, pure, atPC, if_neg (not_not_intro site), if_neg (not_not_intro newSite),
    dataAccess, if_pos inside, widthEq]
  cases access : RISCV64.dataAccess (pc - base).toNat with
  | none => first | rfl | rw [access]
  | some payload =>
    try rw [access]
    rcases payload with ⟨write, reg, disp⟩
    cases reg <;> rfl


private theorem observationHead (base : Word) (s : RAMMachine) (events : List MachineEvent)
    (observed : RISCV64.observe base s = some events) :
    ∃ pc bytes tail, s.regs.get? .PC = some pc ∧ (pc - base).toNat ∈ RISCV64.offsets ∧
      events = .fetch pc bytes :: tail := by
  unfold RISCV64.observe at observed
  cases atPC : s.regs.get? .PC with
  | none => simp [bind, Option.bind, atPC] at observed
  | some pc =>
    simp only [bind, Option.bind, pure, atPC] at observed
    by_cases site : (pc - base).toNat ∈ RISCV64.offsets
    · simp only [if_neg (not_not_intro site)] at observed
      let addrs :=
        if pc.toNat % 4 = 0 then [MachineEvent.fetch pc 4]
        else .fetch pc 2 :: if RISCV64.width (pc - base).toNat = 4 then [.fetch (pc + 2) 2] else []
      have head (suffix : List MachineEvent) :
          ∃ bytes tail, addrs ++ suffix = .fetch pc bytes :: tail := by
        unfold addrs
        split <;> exact ⟨_, _, rfl⟩
      change (match RISCV64.dataAccess (pc - base).toNat with
        | none => some addrs
        | some (write, reg, disp) => _) = some events at observed
      cases access : RISCV64.dataAccess (pc - base).toNat with
      | none =>
        try rw [access] at observed
        have eq := Option.some.inj observed
        obtain ⟨bytes, tail, headEq⟩ := head []
        exact ⟨pc, bytes, tail, rfl, site, eq.symm.trans (by simpa using headEq)⟩
      | some triple =>
        rcases triple with ⟨write, reg, disp⟩
        cases reg <;> simp only [access] at observed
        all_goals first | contradiction | skip
        all_goals
          split at observed
          · contradiction
          · have eq := Option.some.inj observed
            obtain ⟨bytes, tail, headEq⟩ := head _
            exact ⟨pc, bytes, tail, rfl, site, eq.symm.trans headEq⟩
    · rw [if_pos site] at observed
      contradiction

/-- Transport already checked Sail retirement results through the shared
observation prefix. The Sail steps still fetch from the actual starting RAM. -/
theorem common_prefix_fetched {base : Word} {s t : RAMMachine} {events : List MachineEvent}
    (old : RISCV64.Fetched base s events t)
    (inside : ∀ address len, MachineEvent.fetch address len ∈ events → (address - base).toNat < 424) :
    Fetched base s events t := by
  induction old with
  | done => exact .done _
  | next observation execute rest ih =>
    obtain ⟨pc, bytes, tail, atPC, site, head⟩ := observationHead _ _ _ observation
    have premise := inside pc bytes (List.mem_append_left _ (by rw [head]; simp))
    exact .next ((observeAgreement _ _ _ atPC premise site).trans observation) execute
      (ih (fun a n member => inside a n (List.mem_append_right _ member)))

def pendingAdded (base : Word) (s : RAMMachine) (sum : Word) : RAMMachine :=
  put (put (put s .nextPC (base + 292)) .x28 sum) .PC (base + 292)

def pendingBranchStage (base : Word) (s : RAMMachine) (sum : Word) : RAMMachine :=
  put (pendingAdded base s sum) .nextPC (base + 296)

/-- Check the pending-path addition and carry branch on the rebound image. -/
theorem pending_guard (base : Word) (s : RAMMachine) (sent delay : Word)
    (pc : s.regs.get? .PC = some (base + 288))
    (sentReg : s.regs.get? .x7 = some sent)
    (delayReg : s.regs.get? .x20 = some delay)
    (addAlignment : (base + 288).toNat % 4 = 0)
    (branchAlignment : (base + 292).toNat % 4 = 0)
    (targetAlignment : Sail.BitVec.access (base + 196) 0 = 0#1)
    (addFetch : (fetch ()).run s = .ok (.F_Base (BitVec.append (halfword 290) (halfword 288))) s)
    (branchFetch : (fetch ()).run (pendingAdded base s (sent + delay)) =
      .ok (.F_Base (BitVec.append (halfword 294) (halfword 292))) (pendingAdded base s (sent + delay)))
    (addLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (branchLanding : (currentlyEnabled .Ext_Zicfilp).run (pendingAdded base s (sent + delay)) =
      .ok false (pendingAdded base s (sent + delay)))
    (compressed : (currentlyEnabled .Ext_Zca).run (pendingBranchStage base s (sent + delay)) =
      .ok true (pendingBranchStage base s (sent + delay))) :
    ∃ t, Fetched base s [.fetch (base + 288) 4, .fetch (base + 292) 4] t ∧
      t.regs.get? .PC = some (if (sent + delay).toNat < sent.toNat then base + 196 else base + 296) ∧
      t.regs.get? .x28 = some (sent + delay) ∧ t.mem = s.mem := by
  have addWord : BitVec.append (halfword 290) (halfword 288) = RISCV64.pendingAddWord := by decide +kernel
  have branchWord : BitVec.append (halfword 294) (halfword 292) = RISCV64.pendingBranchWord := by decide +kernel
  rw [addWord] at addFetch
  rw [branchWord] at branchFetch
  obtain ⟨t, execution, h1, h2, h3⟩ := RISCV64.pending_guard base s sent delay pc sentReg delayReg
    addAlignment branchAlignment targetAlignment addFetch branchFetch addLanding branchLanding compressed
  refine ⟨t, common_prefix_fetched execution ?_, h1, h2, h3⟩
  intro address len member
  simp only [List.mem_cons, List.not_mem_nil, or_false, MachineEvent.fetch.injEq] at member
  rcases member with ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst address <;> bv_omega

private def wordAt (off : Nat) : BitVec 32 :=
  BitVec.append (halfword (off + 2)) (halfword off)

private def stage (s : RAMMachine) (pc width : Word) : RAMMachine :=
  put s .nextPC (pc + width)

/-- Execute the inclusive age cutoff on the rebound image. -/
theorem cutoff_gate (base : Word) (s : RAMMachine) (sent cutoff : Word)
    (pc : s.regs.get? .PC = some (base + 278))
    (sentReg : s.regs.get? .x7 = some sent)
    (cutoffReg : s.regs.get? .x21 = some cutoff)
    (unaligned278 : (base + 278).toNat % 4 ≠ 0)
    (aligned280 : (base + 280).toNat % 4 = 0)
    (aligned284 : (base + 284).toNat % 4 = 0)
    (target288 : Sail.BitVec.access (base + 288) 0 = 0#1)
    (target310 : Sail.BitVec.access (base + 310) 0 = 0#1)
    (fetch278 : (fetch ()).run s = .ok (.F_RVC (halfword 278)) s)
    (feature278 : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (fetch280 : let u := RISCV64.sentinelState base s
      (fetch ()).run u = .ok (.F_Base (wordAt 280)) u)
    (landing280 : let u := RISCV64.sentinelState base s
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature280 : let u := stage (RISCV64.sentinelState base s) (base + 280) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (fetch284 : cutoff ≠ -1 → let u := RISCV64.ageState base s cutoff
      (fetch ()).run u = .ok (.F_Base (wordAt 284)) u)
    (landing284 : cutoff ≠ -1 → let u := RISCV64.ageState base s cutoff
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature284 : cutoff ≠ -1 → let u := stage (RISCV64.ageState base s cutoff) (base + 284) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    ∃ t, Fetched base s
      ([.fetch (base + 278) 2, .fetch (base + 280) 4] ++
        if cutoff = -1 then [] else [.fetch (base + 284) 4]) t ∧
      t.regs.get? .PC = some
        (if cutoff ≠ -1 ∧ sent.toNat ≤ cutoff.toNat then base + 310 else base + 288) ∧
      t.mem = s.mem := by
  have opcode278 : halfword 278 = RISCV64.halfword 278 := by decide +kernel
  rw [opcode278] at fetch278
  have opcode280 : wordAt 280 = RISCV64.wordAt 280 := by decide +kernel
  rw [opcode280] at fetch280
  have opcode284 : wordAt 284 = RISCV64.wordAt 284 := by decide +kernel
  rw [opcode284] at fetch284
  obtain ⟨t, execution, pcNext, frame⟩ := RISCV64.cutoff_gate base s sent cutoff pc sentReg cutoffReg unaligned278 aligned280 aligned284 target288 target310
    fetch278 feature278 fetch280 landing280 feature280 fetch284 landing284 feature284
  refine ⟨t, common_prefix_fetched execution ?_, pcNext, frame⟩
  intro address len member
  split at member
  all_goals simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, MachineEvent.fetch.injEq] at member
  · rcases member with ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst address <;> bv_omega
  · rcases member with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst address <;> bv_omega

/-- Execute the inclusive packet-number threshold on the rebound image. -/
theorem packet_number_gate (base : Word) (s : RAMMachine) (largest number : Word)
    (pc : s.regs.get? .PC = some (base + 268))
    (largestReg : s.regs.get? .x23 = some largest)
    (numberReg : s.regs.get? .x6 = some number)
    (ordered : number.toNat ≤ largest.toNat)
    (aligned268 : (base + 268).toNat % 4 = 0)
    (aligned272 : (base + 272).toNat % 4 = 0)
    (unaligned274 : (base + 274).toNat % 4 ≠ 0)
    (target310 : Sail.BitVec.access (base + 310) 0 = 0#1)
    (fetch268 : (fetch ()).run s = .ok (.F_Base (wordAt 268)) s)
    (landing268 : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (fetch272 : let u := RISCV64.packetDistanceState base s largest number
      (fetch ()).run u = .ok (.F_RVC (halfword 272)) u)
    (feature272 : let u := RISCV64.packetDistanceState base s largest number
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (fetch274 : let u := RISCV64.packetThresholdState base s largest number
      (fetch ()).run u = .ok (.F_Base (wordAt 274)) u)
    (landing274 : let u := RISCV64.packetThresholdState base s largest number
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature274 : let u := stage (RISCV64.packetThresholdState base s largest number) (base + 274) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    ∃ t, Fetched base s
      [.fetch (base + 268) 4, .fetch (base + 272) 4, .fetch (base + 274) 2, .fetch (base + 276) 2] t ∧
      t.regs.get? .PC = some (if number.toNat + 3 ≤ largest.toNat then base + 310 else base + 278) ∧
      t.mem = s.mem ∧ (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x28 → r ≠ .x29 →
        t.regs.get? r = s.regs.get? r) := by
  have opcode268 : wordAt 268 = RISCV64.wordAt 268 := by decide +kernel
  rw [opcode268] at fetch268
  have opcode272 : halfword 272 = RISCV64.halfword 272 := by decide +kernel
  rw [opcode272] at fetch272
  have opcode274 : wordAt 274 = RISCV64.wordAt 274 := by decide +kernel
  rw [opcode274] at fetch274
  obtain ⟨t, execution, pcNext, frame, registers⟩ := RISCV64.packet_number_gate base s largest number pc largestReg numberReg ordered aligned268 aligned272 unaligned274 target310
    fetch268 landing268 fetch272 feature272 fetch274 landing274 feature274
  refine ⟨t, common_prefix_fetched execution ?_, pcNext, frame, registers⟩
  intro address len member
  simp only [List.mem_cons, List.not_mem_nil, or_false, MachineEvent.fetch.injEq] at member
  rcases member with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst address <;> bv_omega

end Quic.DetectLoss.RISCV64.Linked
