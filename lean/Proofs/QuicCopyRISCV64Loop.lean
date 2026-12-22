import Expected.QuicCopyRISCV64Loop
import Proofs.QuicCopyRISCV64RAM
import Init.Data.BitVec.Bitblast
import Std.Tactic.BVDecide

noncomputable section
set_option maxRecDepth 4096
namespace Quic.Copy.RISCV64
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

private theorem dstWordRegs (p : LoopInput) (map : LinuxMapping) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) (diff : reg ≠ .x15) :
    (p.dstState map true).regs.get? reg = p.state.regs.get? reg := by
  simp [LoopInput.dstState, LoopInput.storeState, patchedWordRegs, read_put_other, notPC, notNextPC,
    otherViaAdvance, otherViaSetPCs, LoopInput.loadState, diff]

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
    ObservedReplay p.state (iterationEvents p.entry p.src p.dst true) (p.loopState map true) := by
  have pc12 : p.entry + 12#64 + 4#64 = p.entry + 16#64 := pcIncrement p.entry 12 4
  have pc16 : p.entry + 16#64 + 2#64 = p.entry + 18#64 := pcIncrement p.entry 16 2
  have pc18 : p.entry + 18#64 + 2#64 = p.entry + 20#64 := pcIncrement p.entry 18 2
  have pc20 : p.entry + 20#64 + 2#64 = p.entry + 22#64 := pcIncrement p.entry 20 2
  have pc22 : p.entry + 22#64 + 2#64 = p.entry + 24#64 := pcIncrement p.entry 22 2
  have pc24 : p.entry + 24#64 + 2#64 = p.entry + 26#64 := pcIncrement p.entry 24 2
  have pc26 : p.entry + 26#64 + (-14 : Address) = p.entry + 12#64 := by bv_omega
  have skip : ¬ p.remaining.toNat < (8 : Address).toNat := by
    exact Nat.not_lt.mpr ready.enough
  have guard : fetchedStep.run p.state = .ok true (p.loadState true) := by
    have h := branch.2.1 map p.state (p.entry + 12#64) p.remaining 8 ready.guardLive ready.count ready.width ready.exitEven
    simpa only [skip, decide_false, branchResult, Bool.false_eq_true, if_false, pc12,
      LoopInput.loadState, if_true, setPCs] using h
  have load : fetchedStep.run (p.loadState true) = .ok true (p.storeState map true) := by
    have source : (p.loadState true).regs.get? .x11 = some p.src :=
      (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
    have read := mappedRead.1 map _ _ p.src 16 .x11 rfl (.inr ⟨rfl, rfl⟩)
      ready.loadLive source ready.srcAligned
    have result := read (by simpa only [pc16] using ready.readable)
    simpa only [pc16, if_false, LoopInput.storeState, if_true, LoopInput.transferred, advanceRegister] using result
  have store : fetchedStep.run (p.storeState map true) = .ok true (p.dstState map true) := by
    have pointer : (p.storeState map true).regs.get? .x10 = some p.dst :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
    have word : (p.storeState map true).regs.get? .x15 = some (p.transferred map true) := by
      unfold LoopInput.storeState advanceRegister
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have write := mappedWrite.1 map _ _ p.dst p.physical _ ready.storeLive pointer word ready.dstAligned
    have result := write (by simpa only [pc18] using ready.writable)
    simpa only [pc18, LoopInput.dstState, if_true] using result
  have moveDst : fetchedStep.run (p.dstState map true) = .ok true (p.srcState map true) := by
    have value := (dstWordRegs p map .x10 (by decide) (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 8 20 .x10 rfl .dstWord ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [pc20, LoopInput.srcState, if_true, advanceRegister] using result
  have moveSrc : fetchedStep.run (p.srcState map true) = .ok true (p.countState map true) := by
    have value : (p.srcState map true).regs.get? .x11 = some p.src :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstWordRegs p map .x11 (by decide) (by decide) (by decide)).trans ready.src)
    have result := advance map _ _ p.src 8 22 .x11 rfl .srcWord ready.srcLive.atPC value
      ready.srcLive.aligned (zca_enabled _ ready.srcLive.misa)
      (landing_pads_disabled _ ready.srcLive.user
        (user_landing_disabled _ ready.srcLive.misa ready.srcLive.supervisor ready.srcLive.machine))
      ready.srcLive.image
    simpa only [pc22, LoopInput.countState, if_true, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState map true) = .ok true (p.jumpState map true) := by
    have value : (p.countState map true).regs.get? .x12 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((dstWordRegs p map .x12 (by decide) (by decide) (by decide)).trans ready.count))
    have result := advance map _ _ p.remaining (-8) 24 .x12 rfl .countWord ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [pc24, LoopInput.jumpState, if_true, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState map true) = .ok true (p.loopState map true) := by
    have even : Sail.BitVec.access (p.entry + 26#64 + (-14 : Address)) 0 = 0#1 := by
      rw [pc26]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState map true) (p.entry + 26#64) 26 (-14)
      (.inl ⟨rfl, rfl⟩) ready.jumpLive even
    rw [pc26] at result
    exact result
  have source : (p.loadState true).regs.get? .x11 = some p.src :=
    (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
  have destination : (p.storeState map true).regs.get? .x10 = some p.dst :=
    (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
  apply observedAt ready.guardLive (by decide) _ _ rfl rfl guard
  apply observedAt ready.loadLive (by decide) _ _ rfl ?_ load
  · apply observedAt ready.storeLive (by decide) _ _ rfl ?_ store
    · apply observedAt ready.dstLive (by decide) _ _ rfl rfl moveDst
      apply observedAt ready.srcLive (by decide) _ _ rfl rfl moveSrc
      apply observedAt ready.countLive (by decide) _ _ rfl rfl decrease
      apply observedAt ready.jumpLive (by decide) _ _ rfl rfl back
      exact .done _
    · simp [observe, destination, show sign_extend (m := 64) (0#12) = 0#64 by rfl]
  · simp [observe, source, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem wordIteration : WordIterationExpected := by
  intro p map ready
  exact (wordObserved p map ready).erase

private theorem dstByteRegs (p : LoopInput) (map : LinuxMapping) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) (diff : reg ≠ .x15) :
    (p.dstState map false).regs.get? reg = p.state.regs.get? reg := by
  simp [LoopInput.dstState, LoopInput.storeState, patchRAM, read_put_other, notPC, notNextPC,
    otherViaAdvance, otherViaSetPCs, LoopInput.loadState, diff]

private theorem byteObserved (p : LoopInput) (map : LinuxMapping) (ready : ByteLoopReady p map) :
    ObservedReplay p.state (iterationEvents p.entry p.src p.dst false) (p.loopState map false) := by
  have pc28 : p.entry + 28#64 + 2#64 = p.entry + 30#64 := pcIncrement p.entry 28 2
  have pc30 : p.entry + 30#64 + 4#64 = p.entry + 34#64 := pcIncrement p.entry 30 4
  have pc34 : p.entry + 34#64 + 4#64 = p.entry + 38#64 := pcIncrement p.entry 34 4
  have pc38 : p.entry + 38#64 + 2#64 = p.entry + 40#64 := pcIncrement p.entry 38 2
  have pc40 : p.entry + 40#64 + 2#64 = p.entry + 42#64 := pcIncrement p.entry 40 2
  have pc42 : p.entry + 42#64 + 2#64 = p.entry + 44#64 := pcIncrement p.entry 42 2
  have pc44 : p.entry + 44#64 + (-16 : Address) = p.entry + 28#64 := by bv_omega
  have skip : (p.remaining == 0) = false := by simpa using ready.enough
  have guard : fetchedStep.run p.state = .ok true (p.loadState false) := by
    have h := branch.2.2 map p.state (p.entry + 28#64) p.remaining ready.guardLive ready.count ready.exitEven
    simpa only [skip, branchResult, Bool.false_eq_true, if_false, pc28,
      LoopInput.loadState, setPCs] using h
  have load : fetchedStep.run (p.loadState false) = .ok true (p.storeState map false) := by
    have source : (p.loadState false).regs.get? .x11 = some p.src :=
      (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
    have read := mappedRead.2 map _ _ p.src ready.loadLive source
    have result := read (by simpa only [pc30] using ready.readable)
    simpa only [pc30, if_false, LoopInput.storeState, LoopInput.transferred, advanceRegister] using result
  have store : fetchedStep.run (p.storeState map false) = .ok true (p.dstState map false) := by
    have pointer : (p.storeState map false).regs.get? .x10 = some p.dst :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
    have word : (p.storeState map false).regs.get? .x15 = some (p.transferred map false) := by
      unfold LoopInput.storeState advanceRegister
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have write := mappedWrite.2 map _ _ p.dst p.physical _ ready.storeLive pointer word
    have result := write (by simpa only [pc34] using ready.writable)
    simpa only [pc34, LoopInput.dstState, if_false] using result
  have moveDst : fetchedStep.run (p.dstState map false) = .ok true (p.srcState map false) := by
    have value := (dstByteRegs p map .x10 (by decide) (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 1 38 .x10 rfl .dstByte ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [pc38, LoopInput.srcState, if_false, advanceRegister] using result
  have moveSrc : fetchedStep.run (p.srcState map false) = .ok true (p.countState map false) := by
    have value : (p.srcState map false).regs.get? .x11 = some p.src :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstByteRegs p map .x11 (by decide) (by decide) (by decide)).trans ready.src)
    have result := advance map _ _ p.src 1 40 .x11 rfl .srcByte ready.srcLive.atPC value
      ready.srcLive.aligned (zca_enabled _ ready.srcLive.misa)
      (landing_pads_disabled _ ready.srcLive.user
        (user_landing_disabled _ ready.srcLive.misa ready.srcLive.supervisor ready.srcLive.machine))
      ready.srcLive.image
    simpa only [pc40, LoopInput.countState, if_false, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState map false) = .ok true (p.jumpState map false) := by
    have value : (p.countState map false).regs.get? .x12 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((dstByteRegs p map .x12 (by decide) (by decide) (by decide)).trans ready.count))
    have result := advance map _ _ p.remaining (-1) 42 .x12 rfl .countByte ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [pc42, LoopInput.jumpState, if_false, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState map false) = .ok true (p.loopState map false) := by
    have even : Sail.BitVec.access (p.entry + 44#64 + (-16 : Address)) 0 = 0#1 := by
      rw [pc44]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState map false) (p.entry + 44#64) 44 (-16)
      (.inr ⟨rfl, rfl⟩) ready.jumpLive even
    rw [pc44] at result
    exact result
  have source : (p.loadState false).regs.get? .x11 = some p.src :=
    (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
  have destination : (p.storeState map false).regs.get? .x10 = some p.dst :=
    (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
  apply observedAt ready.guardLive (by decide) _ _ rfl rfl guard
  apply observedAt ready.loadLive (by decide) _ _ rfl ?_ load
  · apply observedAt ready.storeLive (by decide) _ _ rfl ?_ store
    · apply observedAt ready.dstLive (by decide) _ _ rfl rfl moveDst
      apply observedAt ready.srcLive (by decide) _ _ rfl rfl moveSrc
      apply observedAt ready.countLive (by decide) _ _ rfl rfl decrease
      apply observedAt ready.jumpLive (by decide) _ _ rfl rfl back
      exact .done _
    · simp [observe, destination, show sign_extend (m := 64) (0#12) = 0#64 by rfl]
  · simp [observe, source, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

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

private theorem nextRemaining (map : LinuxMapping) (phys : Address → Address)
    (p : LoopInput) (phase : Bool) (h : needsTransfer p phase) :
    (nextInput map phys p phase).remaining.toNat =
      p.remaining.toNat - (if phase then 8 else 1) := by
  have fits := enoughCount p phase h
  have size := p.remaining.isLt
  cases phase <;> simp [nextInput, BitVec.toNat_sub] at fits ⊢
  all_goals omega

private theorem leaveWordPhase {map : LinuxMapping} {phy : Address → Address} {start : LoopInput}
    {phase : Bool} {target : Address} {p : LoopInput}
    (grants : LoopGrants map phy start phase target)
    (reach : Reachable map phy start phase p true) (stop : ¬ needsTransfer p true) :
    ObservedReplay p.state [⟨p.entry + 12, none, none⟩] (enterTail p).state := by
  obtain ⟨live, count, width, even⟩ := grants.leaveWords p reach stop
  have aligned : Sail.BitVec.access (p.entry + 12#64 + 16#64) 0 = 0#1 := by
    rw [pcIncrement p.entry 12 16]
    exact even
  have move := branch.2.1 map p.state (p.entry + 12#64) p.remaining 8 live count width aligned
  have cmp : p.remaining.toNat < (8 : Address).toNat := Nat.lt_of_not_ge stop
  have shift : p.entry + 12#64 + (16 : Address) = p.entry + 28#64 := pcIncrement p.entry 12 16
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
    (value : RegisterType written) (scratch : CopyScratch written) :
    RegistersPreserved s (advanceRegister s pc written value) := by
  intro reg separate
  apply otherViaAdvance
  · exact fun h => separate (.inl h)
  · exact fun h => separate (.inr (.inl h))
  · exact fun h => separate (h.symm ▸ scratch)

private theorem preservedTrans {s t u : RAMMachine}
    (a : RegistersPreserved s t) (b : RegistersPreserved t u) : RegistersPreserved s u :=
  fun reg separated => (b reg separated).trans (a reg separated)

/-- The final branch, success value and return of the linked copy routine. -/
def exitState (q : LoopInput) (target : Address) :=
  setPCs (advanceRegister (setPCs q.state (q.entry+46#64)) (q.entry+48#64) .x10 0) target

private theorem finishBytePhase {map : LinuxMapping} {phy : Address → Address} {start : LoopInput}
    {phase : Bool} {target : Address} {p : LoopInput}
    (grants : LoopGrants map phy start phase target)
    (reach : Reachable map phy start phase p false) (stop : ¬ needsTransfer p false)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    ∃ out, ObservedReplay p.state [⟨p.entry + 28, none, none⟩, ⟨p.entry + 46, none, none⟩, ⟨p.entry + 48, none, none⟩] out ∧ out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ out.mem = p.state.mem ∧ RegistersPreserved p.state out ∧
      out = exitState p target := by
  obtain ⟨live, count, even, statusLive, leaveLive, atLink⟩ := grants.finishBytes p reach stop
  have zero : p.remaining = 0 := Classical.byContradiction stop
  let status := setPCs p.state (p.entry + 46#64)
  let leave := advanceRegister status (p.entry + 48#64) .x10 0
  have pc28 : p.entry + 28#64 + 18#64 = p.entry + 46#64 := pcIncrement p.entry 28 18
  have pc46 : p.entry + 46#64 + 2#64 = p.entry + 48#64 := pcIncrement p.entry 46 2
  have branchExit : fetchedStep.run p.state = .ok true status := by
    have br := branch.2.2 map _ _ p.remaining live count (by rwa [pc28])
    simpa [zero, branchResult, pc28, status, setPCs] using br
  have success : fetchedStep.run status = .ok true leave := by
    have result := setSuccess map status (p.entry + 46#64) statusLive.atPC statusLive.aligned
      (zca_enabled _ statusLive.misa)
      (landing_pads_disabled _ statusLive.user
        (user_landing_disabled _ statusLive.misa statusLive.supervisor statusLive.machine))
      statusLive.image
    simpa only [pc46, leave, advanceRegister] using result
  have returned := resumeLink map leave _ target leaveLive.atPC atLink leaveLive.aligned targetEven
    leaveLive.misa leaveLive.supervisor leaveLive.machine leaveLive.user leaveLive.image
  refine ⟨setPCs leave target, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · apply observedAt live (by decide) _ _ rfl rfl branchExit
    apply observedAt statusLive (by decide) _ _ rfl rfl success
    exact observedAt leaveLive (by decide) _ _ rfl rfl returned (.done _)
  · exact read_put _ _ _
  · rw [otherViaSetPCs _ _ _ (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · apply preservedTrans (preservedSetPCs _ _)
    apply preservedTrans (preservedAdvance _ _ .x10 0 (by simp [CopyScratch]))
    exact preservedSetPCs _ _

private theorem loopReachesTerminal (map : LinuxMapping) (physicalAt : Address → Address)
    (start : LoopInput) (eight : Bool) (target : Address)
    (targetEven : Sail.BitVec.access target 0 = 0#1)
    (grants : LoopGrants map physicalAt start eight target) :
    let events := loopEvents start.entry start.src start.dst start.remaining.toNat eight
    ∃ out terminal, ObservedReplay start.state events out ∧ events.length ≤ 7 * start.remaining.toNat + (if eight then 4 else 3) ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
      Reachable map physicalAt start eight terminal false ∧ terminal.remaining = 0 ∧
      out.mem = terminal.state.mem ∧ RegistersPreserved terminal.state out ∧ out = exitState terminal target := by
  let measure (p : LoopInput) (phase : Bool) := 2 * p.remaining.toNat + if phase then 1 else 0
  have terminate : ∀ p phase, Reachable map physicalAt start eight p phase →
      let events := loopEvents p.entry p.src p.dst p.remaining.toNat phase
      ∃ out terminal, ObservedReplay p.state events out ∧ events.length ≤ 7 * p.remaining.toNat + (if phase then 4 else 3) ∧
        out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
        Reachable map physicalAt start eight terminal false ∧ terminal.remaining = 0 ∧
        out.mem = terminal.state.mem ∧ RegistersPreserved terminal.state out ∧ out = exitState terminal target := by
    intro p phase reach
    generalize eq : measure p phase = k
    induction k using Nat.strongRecOn generalizing p phase with
    | ind k ih =>
      by_cases take : needsTransfer p phase
      · let next := nextInput map physicalAt p phase
        have remain : next.remaining.toNat = p.remaining.toNat - (if phase then 8 else 1) :=
          nextRemaining map physicalAt p phase take
        have fits := enoughCount p phase take
        have smaller : measure next phase < k := by
          rw [← eq]
          dsimp only [measure]
          rw [remain]
          cases phase <;> simp at fits ⊢ <;> omega
        have head : ObservedReplay p.state (iterationEvents p.entry p.src p.dst phase) next.state := by
          cases phase
          · exact byteObserved p map (grants.byte p reach take)
          · exact wordObserved p map (grants.word p reach take)
        obtain ⟨out, terminal, rest, bound, ret, status, reachTerminal, zero, memory, registers⟩ :=
          ih _ smaller next phase (.transfer reach take) rfl
        have events : loopEvents p.entry p.src p.dst p.remaining.toNat phase =
            iterationEvents p.entry p.src p.dst phase ++
              loopEvents next.entry next.src next.dst next.remaining.toNat phase := by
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
          have events : loopEvents p.entry p.src p.dst p.remaining.toNat false =
              [⟨p.entry + 28, none, none⟩, ⟨p.entry + 46, none, none⟩, ⟨p.entry + 48, none, none⟩] := by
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
          have events : loopEvents p.entry p.src p.dst p.remaining.toNat true =
              [⟨p.entry + 12, none, none⟩] ++ loopEvents next.entry next.src next.dst next.remaining.toNat false := by
            rw [loopEvents]
            simp [next, enterTail, show ¬ 8 ≤ p.remaining.toNat from take]
          refine ⟨out, terminal, ?_, ?_, ret, status, reachTerminal, zero, memory, registers⟩
          · rw [events]
            exact (leaveWordPhase grants reach take).thenDo rest
          · rw [events, List.length_append]
            change (loopEvents next.entry next.src next.dst next.remaining.toNat false).length ≤ 7 * p.remaining.toNat + 3 at bound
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
  have pc2 : p.entry + 2#64 + 4#64 = p.entry + 6#64 := pcIncrement p.entry 2 4
  have pc6 : p.entry + 6#64 + 2#64 = p.entry + 8#64 := pcIncrement p.entry 6 2
  have pc8fall : p.entry + 8#64 + 2#64 = p.entry + 10#64 := pcIncrement p.entry 8 2
  have pc8jump : p.entry + 8#64 + (20 : Address) = p.entry + 28#64 := pcIncrement p.entry 8 20
  have pc10 : p.entry + 10#64 + 2#64 = p.entry + 12#64 := pcIncrement p.entry 10 2
  have load : fetchedStep.run p.state = .ok true (p.loaded map) := by
    have result := mappedRead.1 map p.state p.entry p.countPointer 0 .x12 rfl
      (.inl ⟨rfl, rfl⟩) ready.entryLive ready.countPtr ready.alignedCount ready.countGrant
    exact result
  have combine : fetchedStep.run (p.loaded map) = .ok true (p.maskState map) := by
    have dst : (p.loaded map).regs.get? .x10 = some p.dst :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans ready.dst
    have src : (p.loaded map).regs.get? .x11 = some p.src :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans ready.src
    have result := setup.1 map _ _ p.dst p.src ready.combineLive dst src
    simpa only [pc2, EntryInput.maskState, advanceRegister] using result
  have mask : fetchedStep.run (p.maskState map) = .ok true (p.guardState map) := by
    have v : (p.maskState map).regs.get? .x13 = some (p.dst ||| p.src) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have result := setup.2.1 map _ _ _ ready.maskLive v
    simpa only [pc6, EntryInput.guardState, advanceRegister] using result
  have guard : fetchedStep.run (p.guardState map) = .ok true
      (if p.eight then p.widthState map else (p.initialized map)) := by
    have v : (p.guardState map).regs.get? .x13 = some ((p.dst ||| p.src) &&& 7) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have jumpEven : Sail.BitVec.access (p.entry + 8#64 + 20#64) 0 = 0#1 := by
      rw [pcIncrement p.entry 8 20]
      exact ready.byteEven
    have result := branch.1 map _ _ _ ready.guardLive v jumpEven
    by_cases aligned : p.eight = true
    · simp only [EntryInput.eight] at aligned
      simpa only [EntryInput.eight, aligned, bne, Bool.not_true, branchResult, if_false, if_true,
        Bool.false_eq_true, pc8fall, EntryInput.widthState, setPCs] using result
    · have zero : (((p.dst ||| p.src) &&& 7) != 0) = true := by
        have nonzero : ((p.dst ||| p.src) &&& 7) ≠ 0 := by
          intro eq
          apply aligned
          simp only [EntryInput.eight, beq_iff_eq]
          exact eq
        simpa using nonzero
      simpa only [aligned, zero, branchResult, if_true, if_false, pc8jump, EntryInput.initialized, setPCs] using result
  unfold entryEvents
  by_cases aligned : p.eight = true
  · rw [if_pos aligned] at guard ⊢
    have init : fetchedStep.run (p.widthState map) = .ok true (p.start map physicalAt).state := by
      have result := setup.2.2 map _ _ (ready.wordLive aligned)
      simpa only [pc10, EntryInput.start, EntryInput.initialized, aligned, if_true, advanceRegister] using result
    apply observedAt ready.entryLive (by decide) _ _ rfl ?_ load
    · apply observedAt ready.combineLive (by decide) _ _ rfl rfl combine
      apply observedAt ready.maskLive (by decide) _ _ rfl rfl mask
      apply observedAt ready.guardLive (by decide) _ _ rfl rfl guard
      exact observedAt (ready.wordLive aligned) (by decide) _ _ rfl rfl init (.done _)
    · simp [observe, ready.countPtr, show sign_extend (m := 64) (0#12) = 0#64 by rfl]
  · rw [if_neg aligned] at guard ⊢
    apply observedAt ready.entryLive (by decide) _ _ rfl ?_ load
    · apply observedAt ready.combineLive (by decide) _ _ rfl rfl combine
      apply observedAt ready.maskLive (by decide) _ _ rfl rfl mask
      exact observedAt ready.guardLive (by decide) _ _ rfl rfl guard (.done _)
    · simp [observe, ready.countPtr, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem entryStartsLoop : EntryExpected := by
  intro p map physicalAt ready
  have replay := (entryObserved p map physicalAt ready).erase
  by_cases aligned : p.eight = true <;> simpa [entryEvents, aligned] using replay


theorem callTerminates : CallTerminationExpected := by
  intro p map physicalAt target ready even grants
  have first := entryStartsLoop p map physicalAt ready
  obtain ⟨n, out, rest, bounds, ret, success⟩ :=
    loopTerminates map physicalAt (p.start map physicalAt) p.eight target even grants
  refine ⟨_, out, first.thenDo rest, ?_, ret, success⟩
  change n ≤ 7 * (p.remaining map).toNat + (if p.eight then 4 else 3) at bounds
  by_cases h : p.eight = true <;> simp [h] at bounds ⊢ <;> omega

private theorem mappedWordByte (map : LinuxMapping) (src : Address) (i : Nat) (small : i < 8) :
    ((mappedBytes map src 8 >>> (8 * i)).setWidth 8) = map.byteAt (src + BitVec.ofNat 64 i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mappedBytes, BitVec.add_assoc]
  all_goals
    generalize map.byteAt src = b0
    generalize map.byteAt (src + 1#64) = b1
    generalize map.byteAt (src + 2#64) = b2
    generalize map.byteAt (src + 3#64) = b3
    generalize map.byteAt (src + 4#64) = b4
    generalize map.byteAt (src + 5#64) = b5
    generalize map.byteAt (src + 6#64) = b6
    generalize map.byteAt (src + 7#64) = b7
    bv_decide

private def Prefix (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (q : LoopInput) (done : Nat) : Prop :=
  done + q.remaining.toNat = (p.remaining map).toNat ∧
  q.src = p.src + BitVec.ofNat 64 done ∧
  q.dst = p.dst + BitVec.ofNat 64 done ∧
  q.physical = physicalAt q.dst ∧
  (∀ i, i < done → q.state.mem[(destinationAt p.dst physicalAt i).toNat]? =
    some (map.byteAt (p.src + BitVec.ofNat 64 i))) ∧
  (∀ index : Nat, (∀ i, i < done → index ≠ (destinationAt p.dst physicalAt i).toNat) →
    q.state.mem[index]? = p.state.mem[index]?)

private theorem byteNextMemory (map : LinuxMapping) (physicalAt : Address → Address) (q : LoopInput) :
    (nextInput map physicalAt q false).state.mem =
      (patchRAM q.state q.physical ((q.transferred map false).truncate 8)).mem := rfl

private theorem wordNextMemory (map : LinuxMapping) (physicalAt : Address → Address) (q : LoopInput) :
    (nextInput map physicalAt q true).state.mem =
      (patchWord q.state q.physical (q.transferred map true)).mem := rfl

private theorem transferBytes {p : EntryInput} {map : LinuxMapping} {physicalAt : Address → Address}
    {q : LoopInput} {phase : Bool} {done : Nat}
    (placement : DestinationPlacement p map physicalAt)
    (reach : Reachable map physicalAt (p.start map physicalAt) p.eight q phase)
    (take : needsTransfer q phase) (src : q.src = p.src + BitVec.ofNat 64 done)
    (dst : q.dst = p.dst + BitVec.ofNat 64 done) (physical : q.physical = physicalAt q.dst) :
    let step := if phase then 8 else 1
    let next := nextInput map physicalAt q phase
    (∀ j, j < step → next.state.mem[(destinationAt p.dst physicalAt (done + j)).toNat]? =
      some (map.byteAt (p.src + BitVec.ofNat 64 (done + j)))) ∧
    (∀ index : Nat,
      (∀ j, j < step → index ≠ (destinationAt p.dst physicalAt (done + j)).toNat) →
      next.state.mem[index]? = q.state.mem[index]?) := by
  have addr (j : Nat) : destinationAt p.dst physicalAt (done + j) =
      physicalAt (q.dst + BitVec.ofNat 64 j) := by
    rw [dst, pcIncrement]
    rfl
  have atSource (j : Nat) : q.src + BitVec.ofNat 64 j = p.src + BitVec.ofNat 64 (done + j) := by
    rw [src, pcIncrement]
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
      have value : ((q.transferred map false).truncate 8) = map.byteAt (p.src + BitVec.ofNat 64 (done + 0)) := by
        rw [← atSource]
        simp only [LoopInput.transferred, if_false, Bool.false_eq_true, mappedBytes, BitVec.add_zero]
        generalize map.byteAt q.src = k
        bv_decide
      rw [value]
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
      exact congrArg some ((mappedWordByte map q.src j h).trans (congrArg map.byteAt (atSource j)))
    · intro index outside
      apply patchWord_outside
      intro j hj
      rw [← atDst j hj]
      exact outside j hj

private theorem extendsPrefix {p : EntryInput} {map : LinuxMapping} {physicalAt : Address → Address}
    {q : LoopInput} {phase : Bool} {done : Nat}
    (placement : DestinationPlacement p map physicalAt)
    (reach : Reachable map physicalAt (p.start map physicalAt) p.eight q phase)
    (take : needsTransfer q phase) (previous : Prefix p map physicalAt q done) :
    Prefix p map physicalAt (nextInput map physicalAt q phase) (done + if phase then 8 else 1) := by
  obtain ⟨total, src, dst, physical, contents, frame⟩ := previous
  let width := if phase then 8 else 1
  have enough : width ≤ q.remaining.toNat := enoughCount q phase take
  obtain ⟨patch, outside⟩ := transferBytes placement reach take src dst physical
  have bounds : done + width ≤ (p.remaining map).toNat := by omega
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [nextRemaining _ _ _ _ take]
    dsimp only [width] at enough ⊢
    omega
  · cases phase
    · change q.src + 1#64 = p.src + BitVec.ofNat 64 (done + 1)
      rw [src, pcIncrement]
    · change q.src + 8#64 = p.src + BitVec.ofNat 64 (done + 8)
      rw [src, pcIncrement]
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
    (reachable : Reachable map physicalAt (p.start map physicalAt) p.eight q phase) :
    ∃ done, Prefix p map physicalAt q done := by
  induction reachable with
  | initial =>
    have memory : (p.initialized map).mem = p.state.mem := by
      unfold EntryInput.initialized
      split <;> rfl
    refine ⟨0, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp [EntryInput.start]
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

private theorem iterationRegisters (map : LinuxMapping) (physicalAt : Address → Address)
    (q : LoopInput) (phase : Bool) :
    RegistersPreserved q.state (nextInput map physicalAt q phase).state := by
  intro reg excluded
  have pc : reg ≠ .PC := fun h => excluded (.inl h)
  have next : reg ≠ .nextPC := fun h => excluded (.inr (.inl h))
  have a0 : reg ≠ .x10 := fun h => excluded (by simp [CopyScratch, h])
  have a1 : reg ≠ .x11 := fun h => excluded (by simp [CopyScratch, h])
  have a2 : reg ≠ .x12 := fun h => excluded (by simp [CopyScratch, h])
  have a5 : reg ≠ .x15 := fun h => excluded (by simp [CopyScratch, h])
  cases phase <;>
    simp [nextInput, LoopInput.loopState, LoopInput.jumpState, LoopInput.countState,
      LoopInput.srcState, LoopInput.dstState, LoopInput.storeState, LoopInput.loadState,
      otherViaSetPCs, otherViaAdvance, patchedWordRegs, patchRAM, read_put_other,
      pc, next, a0, a1, a2, a5]

private theorem entryRegisters (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address) :
    RegistersPreserved p.state (p.start map physicalAt).state := by
  have load := preservedAdvance p.state (p.entry + 2#64) .x12 (p.remaining map) (by simp [CopyScratch])
  have combine := preservedAdvance (p.loaded map) (p.entry + 6#64) .x13 (p.dst ||| p.src) (by simp [CopyScratch])
  have mask := preservedAdvance (p.maskState map) (p.entry + 8#64) .x13 ((p.dst ||| p.src) &&& 7)
    (by simp [CopyScratch])
  have prepared : RegistersPreserved p.state (p.guardState map) :=
    preservedTrans load (preservedTrans combine mask)
  simp only [EntryInput.start, EntryInput.initialized]
  split
  · apply preservedTrans prepared
    apply preservedTrans (preservedSetPCs _ _)
    exact preservedAdvance _ _ .x14 8 (by simp [CopyScratch])
  · exact preservedTrans prepared (preservedSetPCs _ _)

private theorem reachableRegisters {p : EntryInput} {map : LinuxMapping}
    {physicalAt : Address → Address} {q : LoopInput} {phase : Bool}
    (reach : Reachable map physicalAt (p.start map physicalAt) p.eight q phase) :
    RegistersPreserved p.state q.state := by
  induction reach with
  | initial => exact entryRegisters p map physicalAt
  | transfer _ _ ih => exact preservedTrans ih (iterationRegisters _ _ _ _)
  | enterBytes _ _ ih => exact preservedTrans ih (preservedSetPCs _ _)

/-- Keep the reachable loop state for callers that must preserve the complete platform frame. -/
theorem callObservedState (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (target : Address) (ready : EntryReady p map) (even : Sail.BitVec.access target 0 = 0#1)
    (grants : LoopGrants map physicalAt (p.start map physicalAt) p.eight target)
    (placement : DestinationPlacement p map physicalAt) :
    let events := callEvents p map
    ∃ out, ObservedReplay p.state events out ∧ events.length ≤ 7 * (p.remaining map).toNat + 9 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
      Snapshot p map physicalAt out ∧ RegistersPreserved p.state out ∧
      ∃ q, Reachable map physicalAt (p.start map physicalAt) p.eight q false ∧ out = exitState q target := by
  have first := entryObserved p map physicalAt ready
  obtain ⟨out, terminal, observed, bounds, ret, success, reach, zero, memory, registers, state⟩ :=
    loopReachesTerminal map physicalAt (p.start map physicalAt) p.eight target even grants
  obtain ⟨done, total, _, _, _, contents, frame⟩ := reachedPrefix placement reach
  have completed : done = (p.remaining map).toNat := by simpa [zero] using total
  subst done
  refine ⟨out, first.thenDo observed, ?_, ret, success, ?_, preservedTrans (reachableRegisters reach) registers,
    terminal, reach, state⟩
  · unfold callEvents
    rw [List.length_append]
    change (loopEvents p.entry p.src p.dst (p.remaining map).toNat p.eight).length ≤ 7 * (p.remaining map).toNat + (if p.eight then 4 else 3) at bounds
    by_cases h : p.eight = true <;> simp [entryEvents, h] at bounds ⊢ <;> omega
  · unfold Snapshot
    rw [memory]
    exact ⟨contents, frame⟩

theorem callObserved : ObservedCallExpected := by
  intro p map physicalAt target ready even grants placement
  obtain ⟨out, exec, bound, ret, status, snapshot, frame, _⟩ :=
    callObservedState p map physicalAt target ready even grants placement
  exact ⟨out, exec, bound, ret, status, snapshot, frame⟩

theorem callFramed : FramedExpected := by
  intro p map physicalAt target ready even grants placement
  obtain ⟨out, exec, bound, ret, status, snapshot, frame⟩ := callObserved p map physicalAt target ready even grants placement
  exact ⟨_, out, exec.erase, bound, ret, status, snapshot, frame⟩

theorem callCopies : FunctionalExpected := by
  intro p map physicalAt target ready even grants placement
  obtain ⟨n, out, exec, bound, ret, status, snapshot, _⟩ := callFramed p map physicalAt target ready even grants placement
  exact ⟨n, out, exec, bound, ret, status, snapshot⟩

end Quic.Copy.RISCV64
