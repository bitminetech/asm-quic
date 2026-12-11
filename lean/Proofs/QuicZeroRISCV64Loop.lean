import Expected.QuicZeroRISCV64Loop
import Proofs.QuicZeroRISCV64RAM
import Init.Data.BitVec.Bitblast
import Std.Tactic.BVDecide

noncomputable section
set_option maxRecDepth 4096
namespace Quic.Zero.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem pcIncrement (base : Address) (pc delta : Nat) :
    base + BitVec.ofNat 64 pc + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (pc + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem otherViaSetPCs (s : RAMMachine) (pc : Address) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) :
    (setPCs s pc).regs.get? reg = s.regs.get? reg := by
  simp [setPCs, read_put_other, notPC, notNextPC]

private theorem otherViaAdvance (s : RAMMachine) (pc : Address) (reg written : Register)
    (value : RegisterType written) (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC)
    (diff : reg ≠ written) :
    (advanceRegister s pc written value).regs.get? reg = s.regs.get? reg := by
  simp [advanceRegister, read_put_other, notPC, notNextPC, diff]

private theorem dstRegs (p : LoopInput) (reg : Register) (eight : Bool)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) :
    (p.dstState eight).regs.get? reg = p.state.regs.get? reg := by
  cases eight <;> simp [LoopInput.dstState, LoopInput.storeState, patchedWordRegs, patchRAM,
    read_put_other, notPC, notNextPC, otherViaSetPCs]

private theorem observedAt {map : LinuxMapping} {s t u : RAMMachine}
    {pc : Address} {offset : Nat} {tail : List Event} {event : Event}
    (live : Live map s pc offset) (member : offset ∈ sites)
    (width : Nat) (inst : instruction) (decode : expandedAt offset = some (width, inst))
    (obs : observe pc inst s = some event) (exec : fetchedStep.run s = .ok true t)
    (rest : ObservedReplay t tail u) : ObservedReplay s (event :: tail) u := by
  have fetched : fetchDecode.run s = .ok (some (width, inst)) s := by
    simpa only [decode] using sourceDecoded live member
  exact ObservedReplay.step live.atPC fetched obs exec rest

private theorem ObservedReplay.erase {s t : RAMMachine} {events : List Event}
    (trace : ObservedReplay s events t) : Replay s events.length t := by
  induction trace with
  | done => exact .done _
  | step _ _ _ run _ ih => exact .step run ih

private theorem wordObserved (p : LoopInput) (map : LinuxMapping) (ready : WordLoopReady p map) :
    ObservedReplay p.state (iterationEvents p.entry p.dst true) (p.loopState true) := by
  have guardPC : p.entry + 4#64 + 4#64 = p.entry + 8#64 := pcIncrement p.entry 4 4
  have storePC : p.entry + 8#64 + 4#64 = p.entry + 12#64 := pcIncrement p.entry 8 4
  have dstPC : p.entry + 12#64 + 2#64 = p.entry + 14#64 := pcIncrement p.entry 12 2
  have countPC : p.entry + 14#64 + 2#64 = p.entry + 16#64 := pcIncrement p.entry 14 2
  have backPC : p.entry + 16#64 + (-12 : Address) = p.entry + 4#64 := by bv_omega
  have skip : ¬ p.remaining.toNat < (8 : Address).toNat := Nat.not_lt.mpr ready.enough
  have guardStep := branch.1 map p.state (p.entry + 4#64) p.remaining 8
    ready.guardLive ready.count ready.width ready.exitEven
  have guard : fetchedStep.run p.state = .ok true (p.storeState true) := by
    simpa only [skip, decide_false, branchResult, Bool.false_eq_true, if_false, guardPC,
      LoopInput.storeState, if_true, setPCs] using guardStep
  have destination : (p.storeState true).regs.get? .x10 = some p.dst :=
    (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst
  have store : fetchedStep.run (p.storeState true) = .ok true (p.dstState true) := by
    have write := mappedWrite.1 map _ _ p.dst p.physical ready.storeLive destination ready.dstAligned
    simpa only [storePC, LoopInput.dstState, if_true] using write (by simpa only [storePC] using ready.writable)
  have moveDst : fetchedStep.run (p.dstState true) = .ok true (p.countState true) := by
    have value := (dstRegs p .x10 true (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 8 12 .x10 rfl .dstWord ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [dstPC, LoopInput.countState, if_true, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState true) = .ok true (p.jumpState true) := by
    have value : (p.countState true).regs.get? .x11 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstRegs p .x11 true (by decide) (by decide)).trans ready.count)
    have result := advance map _ _ p.remaining (-8) 14 .x11 rfl .countWord ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [countPC, LoopInput.jumpState, if_true, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState true) = .ok true (p.loopState true) := by
    have even : Sail.BitVec.access (p.entry + 16#64 + (-12 : Address)) 0 = 0#1 := by
      rw [backPC]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState true) (p.entry + 16#64) 16 (-12)
      (.inl ⟨rfl, rfl⟩) ready.jumpLive even
    rw [backPC] at result
    exact result
  apply observedAt ready.guardLive (by decide) _ _ rfl rfl guard
  apply observedAt ready.storeLive (by decide) _ _ rfl ?_ store
  · apply observedAt ready.dstLive (by decide) _ _ rfl rfl moveDst
    apply observedAt ready.countLive (by decide) _ _ rfl rfl decrease
    apply observedAt ready.jumpLive (by decide) _ _ rfl rfl back
    exact .done _
  · simp [observe, destination, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem wordIteration : WordIterationExpected := by
  intro p map ready
  exact (wordObserved p map ready).erase

private theorem byteObserved (p : LoopInput) (map : LinuxMapping) (ready : ByteLoopReady p map) :
    ObservedReplay p.state (iterationEvents p.entry p.dst false) (p.loopState false) := by
  have guardPC : p.entry + 18#64 + 2#64 = p.entry + 20#64 := pcIncrement p.entry 18 2
  have storePC : p.entry + 20#64 + 4#64 = p.entry + 24#64 := pcIncrement p.entry 20 4
  have dstPC : p.entry + 24#64 + 2#64 = p.entry + 26#64 := pcIncrement p.entry 24 2
  have countPC : p.entry + 26#64 + 2#64 = p.entry + 28#64 := pcIncrement p.entry 26 2
  have backPC : p.entry + 28#64 + (-10 : Address) = p.entry + 18#64 := by bv_omega
  have skip : (p.remaining == 0) = false := by simpa using ready.enough
  have guardStep := branch.2 map p.state (p.entry + 18#64) p.remaining
    ready.guardLive ready.count ready.exitEven
  have guard : fetchedStep.run p.state = .ok true (p.storeState false) := by
    simpa only [skip, branchResult, Bool.false_eq_true, if_false, guardPC,
      LoopInput.storeState, if_false, setPCs] using guardStep
  have destination : (p.storeState false).regs.get? .x10 = some p.dst :=
    (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst
  have store : fetchedStep.run (p.storeState false) = .ok true (p.dstState false) := by
    have write := mappedWrite.2 map _ _ p.dst p.physical ready.storeLive destination
    simpa only [storePC, LoopInput.dstState, if_false] using write (by simpa only [storePC] using ready.writable)
  have moveDst : fetchedStep.run (p.dstState false) = .ok true (p.countState false) := by
    have value := (dstRegs p .x10 false (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 1 24 .x10 rfl .dstByte ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [dstPC, LoopInput.countState, if_false, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState false) = .ok true (p.jumpState false) := by
    have value : (p.countState false).regs.get? .x11 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstRegs p .x11 false (by decide) (by decide)).trans ready.count)
    have result := advance map _ _ p.remaining (-1) 26 .x11 rfl .countByte ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [countPC, LoopInput.jumpState, if_false, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState false) = .ok true (p.loopState false) := by
    have even : Sail.BitVec.access (p.entry + 28#64 + (-10 : Address)) 0 = 0#1 := by
      rw [backPC]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState false) (p.entry + 28#64) 28 (-10)
      (.inr ⟨rfl, rfl⟩) ready.jumpLive even
    rw [backPC] at result
    exact result
  apply observedAt ready.guardLive (by decide) _ _ rfl rfl guard
  apply observedAt ready.storeLive (by decide) _ _ rfl ?_ store
  · apply observedAt ready.dstLive (by decide) _ _ rfl rfl moveDst
    apply observedAt ready.countLive (by decide) _ _ rfl rfl decrease
    apply observedAt ready.jumpLive (by decide) _ _ rfl rfl back
    exact .done _
  · simp [observe, destination, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem byteIteration : ByteIterationExpected := by
  intro p map ready
  exact (byteObserved p map ready).erase

theorem observedIteration : ObservedIterationExpected := ⟨wordObserved, byteObserved⟩

private theorem Replay.thenDo (first : Replay s n t) (rest : Replay t m u) : Replay s (n + m) u := by
  induction first with
  | done => simpa using rest
  | step instruction _ ih => simpa only [Nat.add_right_comm] using Replay.step instruction (ih rest)

private theorem ObservedReplay.thenDo {s t u : RAMMachine} {first rest : List Event}
    (a : ObservedReplay s first t) (b : ObservedReplay t rest u) : ObservedReplay s (first ++ rest) u := by
  induction a with
  | done => exact b
  | step pc fetch obs retire _ ih => exact .step pc fetch obs retire (ih b)

private theorem enoughCount (p : LoopInput) (phase : Bool) (h : needsTransfer p phase) :
    (if phase then 8 else 1) ≤ p.remaining.toNat := by
  cases phase
  · have nonzero : p.remaining ≠ 0 := h
    have ne : p.remaining.toNat ≠ 0 := fun e => nonzero (BitVec.eq_of_toNat_eq e)
    simp
    omega
  · exact h

private theorem nextRemaining (phys : Address → Address)
    (p : LoopInput) (phase : Bool) (h : needsTransfer p phase) :
    (nextInput phys p phase).remaining.toNat =
      p.remaining.toNat - (if phase then 8 else 1) := by
  have fits := enoughCount p phase h
  have size := p.remaining.isLt
  cases phase <;> simp [nextInput, BitVec.toNat_sub] at fits ⊢
  all_goals omega

private theorem leaveWordPhase {map : LinuxMapping} {phy : Address → Address} {start : LoopInput}
    {phase : Bool} {target : Address} {p : LoopInput}
    (grants : LoopGrants map phy start phase target)
    (reach : Reachable map phy start phase p true) (stop : ¬ needsTransfer p true) :
    ObservedReplay p.state [⟨p.entry + 4, none, none⟩] (enterTail p).state := by
  obtain ⟨live, count, width, even⟩ := grants.leaveWords p reach stop
  have aligned : Sail.BitVec.access (p.entry + 4#64 + 14#64) 0 = 0#1 := by
    rw [pcIncrement p.entry 4 14]
    exact even
  have move := branch.1 map p.state (p.entry + 4#64) p.remaining 8 live count width aligned
  have cmp : p.remaining.toNat < (8 : Address).toNat := Nat.lt_of_not_ge stop
  have shift : p.entry + 4#64 + (14 : Address) = p.entry + 18#64 := pcIncrement p.entry 4 14
  have effect : fetchedStep.run p.state = .ok true (enterTail p).state := by
    simpa only [cmp, decide_true, branchResult, if_true, shift, enterTail, setPCs] using move
  exact observedAt live (by decide) _ _ rfl rfl effect (.done _)

private theorem preservedSetPCs (s : RAMMachine) (pc : Address) :
    RegistersPreserved s (setPCs s pc) := by
  intro reg separate
  apply otherViaSetPCs
  · exact fun h => separate (.inl h)
  · exact fun h => separate (.inr (.inl h))

private theorem preservedAdvance (s : RAMMachine) (pc : Address) (written : Register)
    (value : RegisterType written) (scratch : ZeroScratch written) :
    RegistersPreserved s (advanceRegister s pc written value) := by
  intro reg separate
  apply otherViaAdvance
  · exact fun h => separate (.inl h)
  · exact fun h => separate (.inr (.inl h))
  · exact fun h => separate (h.symm ▸ scratch)

private theorem preservedTrans {s t u : RAMMachine}
    (a : RegistersPreserved s t) (b : RegistersPreserved t u) : RegistersPreserved s u :=
  fun reg separated => (b reg separated).trans (a reg separated)

private theorem finishBytePhase {map : LinuxMapping} {phy : Address → Address} {start : LoopInput}
    {phase : Bool} {target : Address} {p : LoopInput}
    (grants : LoopGrants map phy start phase target)
    (reach : Reachable map phy start phase p false) (stop : ¬ needsTransfer p false)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    ∃ out, ObservedReplay p.state [⟨p.entry + 18, none, none⟩, ⟨p.entry + 30, none, none⟩, ⟨p.entry + 32, none, none⟩] out ∧ out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ out.mem = p.state.mem ∧ RegistersPreserved p.state out := by
  obtain ⟨live, count, even, statusLive, leaveLive, atLink⟩ := grants.finishBytes p reach stop
  have zero : p.remaining = 0 := Classical.byContradiction stop
  let status := setPCs p.state (p.entry + 30#64)
  let leave := advanceRegister status (p.entry + 32#64) .x10 0
  have pc28 : p.entry + 18#64 + 12#64 = p.entry + 30#64 := pcIncrement p.entry 18 12
  have pc46 : p.entry + 30#64 + 2#64 = p.entry + 32#64 := pcIncrement p.entry 30 2
  have branchExit : fetchedStep.run p.state = .ok true status := by
    have br := branch.2 map _ _ p.remaining live count (by rwa [pc28])
    simpa [zero, branchResult, pc28, status, setPCs] using br
  have success : fetchedStep.run status = .ok true leave := by
    have result := setSuccess map status (p.entry + 30#64) statusLive.atPC statusLive.aligned
      (zca_enabled _ statusLive.misa)
      (landing_pads_disabled _ statusLive.user
        (user_landing_disabled _ statusLive.misa statusLive.supervisor statusLive.machine))
      statusLive.image
    simpa only [pc46, leave, advanceRegister] using result
  have returned := resumeLink map leave _ target leaveLive.atPC atLink leaveLive.aligned targetEven
    leaveLive.misa leaveLive.supervisor leaveLive.machine leaveLive.user leaveLive.image
  refine ⟨setPCs leave target, ?_, ?_, ?_, rfl, ?_⟩
  · apply observedAt live (by decide) _ _ rfl rfl branchExit
    apply observedAt statusLive (by decide) _ _ rfl rfl success
    exact observedAt leaveLive (by decide) _ _ rfl rfl returned (.done _)
  · exact read_put _ _ _
  · rw [otherViaSetPCs _ _ _ (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · apply preservedTrans (preservedSetPCs _ _)
    apply preservedTrans (preservedAdvance _ _ .x10 0 (by simp [ZeroScratch]))
    exact preservedSetPCs _ _

private theorem loopReachesTerminal (map : LinuxMapping) (physicalAt : Address → Address)
    (start : LoopInput) (eight : Bool) (target : Address)
    (targetEven : Sail.BitVec.access target 0 = 0#1)
    (grants : LoopGrants map physicalAt start eight target) :
    let events := loopEvents start.entry start.dst start.remaining.toNat eight
    ∃ out terminal, ObservedReplay start.state events out ∧ events.length ≤ 5 * start.remaining.toNat + (if eight then 4 else 3) ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
      Reachable map physicalAt start eight terminal false ∧ terminal.remaining = 0 ∧
      out.mem = terminal.state.mem ∧ RegistersPreserved terminal.state out := by
  let measure (p : LoopInput) (phase : Bool) := 2 * p.remaining.toNat + if phase then 1 else 0
  have terminate : ∀ p phase, Reachable map physicalAt start eight p phase →
      let events := loopEvents p.entry p.dst p.remaining.toNat phase
      ∃ out terminal, ObservedReplay p.state events out ∧ events.length ≤ 5 * p.remaining.toNat + (if phase then 4 else 3) ∧
        out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
        Reachable map physicalAt start eight terminal false ∧ terminal.remaining = 0 ∧
        out.mem = terminal.state.mem ∧ RegistersPreserved terminal.state out := by
    intro p phase reach
    generalize eq : measure p phase = k
    induction k using Nat.strongRecOn generalizing p phase with
    | ind k ih =>
      by_cases take : needsTransfer p phase
      · let next := nextInput physicalAt p phase
        have remain : next.remaining.toNat = p.remaining.toNat - (if phase then 8 else 1) :=
          nextRemaining physicalAt p phase take
        have fits := enoughCount p phase take
        have smaller : measure next phase < k := by
          rw [← eq]
          dsimp only [measure]
          rw [remain]
          cases phase <;> simp at fits ⊢ <;> omega
        have head : ObservedReplay p.state (iterationEvents p.entry p.dst phase) next.state := by
          cases phase
          · exact byteObserved p map (grants.byte p reach take)
          · exact wordObserved p map (grants.word p reach take)
        obtain ⟨out, terminal, rest, bound, ret, status, reachTerminal, zero, memory, registers⟩ :=
          ih _ smaller next phase (.transfer reach take) rfl
        have events : loopEvents p.entry p.dst p.remaining.toNat phase =
            iterationEvents p.entry p.dst phase ++
              loopEvents next.entry next.dst next.remaining.toNat phase := by
          rw [loopEvents, if_pos fits, remain]
          cases phase <;> rfl
        refine ⟨out, terminal, ?_, ?_, ret, status, reachTerminal, zero, memory, registers⟩
        · rw [events]
          exact head.thenDo rest
        · rw [events, List.length_append]
          cases phase <;> simp [iterationEvents] at fits remain bound ⊢ <;> omega
      · cases phase
        · obtain ⟨out, replay, ret, status, memory, registers⟩ := finishBytePhase grants reach take targetEven
          have stop : ¬ 1 ≤ p.remaining.toNat := by
            have zero : p.remaining = 0 := Classical.byContradiction take
            simp [zero]
          have events : loopEvents p.entry p.dst p.remaining.toNat false =
              [⟨p.entry + 18, none, none⟩, ⟨p.entry + 30, none, none⟩, ⟨p.entry + 32, none, none⟩] := by
            rw [loopEvents]
            simp [stop]
          refine ⟨out, p, ?_, ?_, ret, status, reach, Classical.byContradiction take, memory, registers⟩
          · rw [events]; exact replay
          · simp [events]
        · let next := enterTail p
          have smaller : measure next false < k := by
            rw [← eq]
            simp [measure, next, enterTail]
          obtain ⟨out, terminal, rest, bound, ret, status, reachTerminal, zero, memory, registers⟩ := ih _ smaller next false (.enterBytes reach take) rfl
          have events : loopEvents p.entry p.dst p.remaining.toNat true =
              [⟨p.entry + 4, none, none⟩] ++ loopEvents next.entry next.dst next.remaining.toNat false := by
            rw [loopEvents]
            simp [next, enterTail, show ¬ 8 ≤ p.remaining.toNat from take]
          refine ⟨out, terminal, ?_, ?_, ret, status, reachTerminal, zero, memory, registers⟩
          · rw [events]
            exact (leaveWordPhase grants reach take).thenDo rest
          · rw [events, List.length_append]
            change (loopEvents next.entry next.dst next.remaining.toNat false).length ≤ 5 * p.remaining.toNat + 3 at bound
            simp
            omega
  exact terminate start eight .initial

theorem loopTerminates : LoopTerminationExpected := by
  intro map physicalAt start eight target targetEven grants
  obtain ⟨out, _, execute, bound, ret, status, _⟩ :=
    loopReachesTerminal map physicalAt start eight target targetEven grants
  exact ⟨_, out, execute.erase, bound, ret, status⟩

private theorem entryObserved (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (ready : EntryReady p map) :
    ObservedReplay p.state (entryEvents p) (p.start map physicalAt).state := by
  have load : fetchedStep.run p.state = .ok true (p.loaded map) :=
    mappedRead map p.state p.entry p.countPointer ready.entryLive ready.countPtr
      ready.alignedCount ready.countGrant
  have init : fetchedStep.run (p.loaded map) = .ok true (p.start map physicalAt).state := by
    have result := setup map _ _ ready.widthLive
    simpa only [pcIncrement p.entry 2 2, EntryInput.start, EntryInput.initialized, advanceRegister] using result
  apply observedAt ready.entryLive (by decide) _ _ rfl ?_ load
  · exact observedAt ready.widthLive (by decide) _ _ rfl rfl init (.done _)
  · simp [observe, ready.countPtr, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem entryStartsLoop : EntryExpected := by
  intro p map physicalAt ready
  exact (entryObserved p map physicalAt ready).erase

theorem callTerminates : CallTerminationExpected := by
  intro p map physicalAt target ready even grants
  have first := entryStartsLoop p map physicalAt ready
  obtain ⟨n, out, rest, bounds, ret, success⟩ :=
    loopTerminates map physicalAt (p.start map physicalAt) true target even grants
  refine ⟨_, out, first.thenDo rest, ?_, ret, success⟩
  change n ≤ 5 * (p.remaining map).toNat + 4 at bounds
  omega

private def Prefix (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (q : LoopInput) (done : Nat) : Prop :=
  done + q.remaining.toNat = (p.remaining map).toNat ∧
  q.dst = p.dst + BitVec.ofNat 64 done ∧
  q.physical = physicalAt q.dst ∧
  (∀ i, i < done → q.state.mem[(destinationAt p.dst physicalAt i).toNat]? =
    some 0) ∧
  (∀ index : Nat, (∀ i, i < done → index ≠ (destinationAt p.dst physicalAt i).toNat) →
    q.state.mem[index]? = p.state.mem[index]?)

private theorem byteNextMemory (physicalAt : Address → Address) (q : LoopInput) :
    (nextInput physicalAt q false).state.mem =
      (patchRAM q.state q.physical 0).mem := rfl

private theorem wordNextMemory (physicalAt : Address → Address) (q : LoopInput) :
    (nextInput physicalAt q true).state.mem =
      (patchWord q.state q.physical 0).mem := rfl

private theorem transferBytes {p : EntryInput} {map : LinuxMapping} {physicalAt : Address → Address}
    {q : LoopInput} {phase : Bool} {done : Nat}
    (placement : DestinationPlacement p map physicalAt)
    (reach : Reachable map physicalAt (p.start map physicalAt) true q phase)
    (take : needsTransfer q phase)
    (dst : q.dst = p.dst + BitVec.ofNat 64 done) (physical : q.physical = physicalAt q.dst) :
    let step := if phase then 8 else 1
    let next := nextInput physicalAt q phase
    (∀ j, j < step → next.state.mem[(destinationAt p.dst physicalAt (done + j)).toNat]? =
      some 0) ∧
    (∀ index : Nat,
      (∀ j, j < step → index ≠ (destinationAt p.dst physicalAt (done + j)).toNat) →
      next.state.mem[index]? = q.state.mem[index]?) := by
  have addr (j : Nat) : destinationAt p.dst physicalAt (done + j) =
      physicalAt (q.dst + BitVec.ofNat 64 j) := by
    rw [dst, pcIncrement]
    rfl
  cases phase
  · dsimp only [Bool.false_eq_true, if_false]
    rw [byteNextMemory]
    have atDst : destinationAt p.dst physicalAt (done + 0) = q.physical := by
      simpa [physical] using addr 0
    constructor
    · intro j h
      have : j = 0 := by simpa using h
      subst j
      rw [atDst]
      exact patchRAM_at _ _ _
    · intro index outside
      have separate := outside 0 (by decide)
      rw [atDst] at separate
      exact patchRAM_outside _ _ _ _ separate
  · dsimp only [if_true]
    rw [wordNextMemory]
    have atDst (j : Nat) (h : j < 8) :
        destinationAt p.dst physicalAt (done + j) = q.physical + BitVec.ofNat 64 j :=
      (addr j).trans (placement.words q reach take j h)
    constructor
    · intro j h
      rw [atDst j h]
      rw [patchWord_byte _ _ _ _ h]
      simp
    · intro index outside
      apply patchWord_outside
      intro j hj
      rw [← atDst j hj]
      exact outside j hj

private theorem extendsPrefix {p : EntryInput} {map : LinuxMapping} {physicalAt : Address → Address}
    {q : LoopInput} {phase : Bool} {done : Nat}
    (placement : DestinationPlacement p map physicalAt)
    (reach : Reachable map physicalAt (p.start map physicalAt) true q phase)
    (take : needsTransfer q phase) (previous : Prefix p map physicalAt q done) :
    Prefix p map physicalAt (nextInput physicalAt q phase) (done + if phase then 8 else 1) := by
  obtain ⟨total, dst, physical, contents, frame⟩ := previous
  let width := if phase then 8 else 1
  have enough : width ≤ q.remaining.toNat := enoughCount q phase take
  obtain ⟨patch, outside⟩ := transferBytes placement reach take dst physical
  have bounds : done + width ≤ (p.remaining map).toNat := by omega
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [nextRemaining _ _ _ take]
    dsimp only [width] at enough ⊢
    omega
  · cases phase
    · change q.dst + 1#64 = p.dst + BitVec.ofNat 64 (done + 1)
      rw [dst, pcIncrement]
    · change q.dst + 8#64 = p.dst + BitVec.ofNat 64 (done + 8)
      rw [dst, pcIncrement]
  · intro i hi
    by_cases copied : i < done
    · rw [outside, contents _ copied]
      intro j hj same
      have ne := placement.distinct i (done + j) (by omega) (by omega) (by omega)
      exact ne (BitVec.eq_of_toNat_eq same)
    · let j := i - done
      have idx : done + j = i := by dsimp [j]; omega
      have valid : j < width := by dsimp [j]; omega
      rw [← idx]
      exact patch j valid
  · intro index excluded
    rw [outside, frame]
    · intro i hi
      exact excluded i (by omega)
    · intro j hj
      exact excluded (done + j) (by omega)

private theorem reachedPrefix {p : EntryInput} {map : LinuxMapping} {physicalAt : Address → Address}
    {q : LoopInput} {phase : Bool}
    (placement : DestinationPlacement p map physicalAt)
    (reachable : Reachable map physicalAt (p.start map physicalAt) true q phase) :
    ∃ done, Prefix p map physicalAt q done := by
  induction reachable with
  | initial =>
    have memory : (p.initialized map).mem = p.state.mem := rfl
    refine ⟨0, ?_, ?_, rfl, ?_, ?_⟩
    · simp [EntryInput.start]
    · simp [EntryInput.start]
    · intro i h
      omega
    · intro i _
      change (p.initialized map).mem[i]? = _
      rw [memory]
  | transfer path take ih =>
    obtain ⟨done, previous⟩ := ih
    exact ⟨_, extendsPrefix placement path take previous⟩
  | enterBytes _ _ ih => exact ih

private theorem iterationRegisters (physicalAt : Address → Address)
    (q : LoopInput) (phase : Bool) :
    RegistersPreserved q.state (nextInput physicalAt q phase).state := by
  intro reg excluded
  have pc : reg ≠ .PC := fun h => excluded (.inl h)
  have next : reg ≠ .nextPC := fun h => excluded (.inr (.inl h))
  have a0 : reg ≠ .x10 := fun h => excluded (by simp [ZeroScratch, h])
  have a1 : reg ≠ .x11 := fun h => excluded (by simp [ZeroScratch, h])
  cases phase <;>
    simp [nextInput, LoopInput.loopState, LoopInput.jumpState, LoopInput.countState,
      LoopInput.dstState, LoopInput.storeState,
      otherViaSetPCs, otherViaAdvance, patchedWordRegs, patchRAM, read_put_other,
      pc, next, a0, a1]

private theorem entryRegisters (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address) :
    RegistersPreserved p.state (p.start map physicalAt).state := by
  have load := preservedAdvance p.state (p.entry + 2#64) .x11 (p.remaining map) (by simp [ZeroScratch])
  exact preservedTrans load (preservedAdvance _ _ .x13 8 (by simp [ZeroScratch]))

private theorem reachableRegisters {p : EntryInput} {map : LinuxMapping}
    {physicalAt : Address → Address} {q : LoopInput} {phase : Bool}
    (reach : Reachable map physicalAt (p.start map physicalAt) true q phase) :
    RegistersPreserved p.state q.state := by
  induction reach with
  | initial => exact entryRegisters p map physicalAt
  | transfer _ _ ih => exact preservedTrans ih (iterationRegisters _ _ _)
  | enterBytes _ _ ih => exact preservedTrans ih (preservedSetPCs _ _)

theorem callObserved : ObservedCallExpected := by
  intro p map physicalAt target ready even grants placement
  have first := entryObserved p map physicalAt ready
  obtain ⟨out, terminal, observed, bounds, ret, success, reach, zero, memory, registers⟩ :=
    loopReachesTerminal map physicalAt (p.start map physicalAt) true target even grants
  obtain ⟨done, total, _, _, contents, frame⟩ := reachedPrefix placement reach
  have completed : done = (p.remaining map).toNat := by simpa [zero] using total
  subst done
  refine ⟨out, first.thenDo observed, ?_, ret, success, ?_, preservedTrans (reachableRegisters reach) registers⟩
  · unfold callEvents
    rw [List.length_append]
    change (loopEvents p.entry p.dst (p.remaining map).toNat true).length ≤ 5 * (p.remaining map).toNat + 4 at bounds
    simp [entryEvents]
    omega
  · unfold Snapshot
    rw [memory]
    exact ⟨contents, frame⟩

theorem callFramed : FramedExpected := by
  intro p map physicalAt target ready even grants placement
  obtain ⟨out, exec, bound, ret, status, snapshot, frame⟩ := callObserved p map physicalAt target ready even grants placement
  exact ⟨_, out, exec.erase, bound, ret, status, snapshot, frame⟩

theorem callZeroes : FunctionalExpected := by
  intro p map physicalAt target ready even grants placement
  obtain ⟨n, out, exec, bound, ret, status, snapshot, _⟩ := callFramed p map physicalAt target ready even grants placement
  exact ⟨n, out, exec, bound, ret, status, snapshot⟩

end Quic.Zero.RISCV64
