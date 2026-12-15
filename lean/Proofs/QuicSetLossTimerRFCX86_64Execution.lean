import Expected.QuicSetLossTimerRFCX86_64Schedule
import Expected.QuicSetLossTimerRFCX86_64CommitOrder
import Proofs.QuicSetLossTimerRFCX86_64Dispatch
import Proofs.QuicSetLossTimerRFCX86_64EntryScan
import Proofs.QuicSetLossTimerRFCX86_64Finish
import Proofs.QuicSetLossTimerRFCSelection
import Lean.Elab.Tactic.BVDecide

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart connectionSize Event smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address ambient)
open Quic.CloseTimer.X86_64 (subApart separateOffset read_write_word stableWord writeN_outside)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem deadline_period_uncapped (r : Recovery) (space : Space) (origin : Word) :
    probeDeadline r space origin = deadline origin
      ((Quic.PTOPeriodUncapped.period space.id r.smooth r.variance r.delay r.backoff).2.getD unset).toNat := by
  have valid : space.id.toNat ≤ 2 := by cases space <;> decide
  have dur : duration r space = Quic.PTOPeriodUncapped.duration space.id r.smooth
      r.variance r.delay r.backoff := by cases space <;> rfl
  unfold probeDeadline Quic.PTOPeriodUncapped.period
  rw [← dur]
  simp only [valid, true_and]
  split
  · rename_i fits
    simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · rename_i over
    have lm : latest.toNat = 18446744073709551614 := by decide
    have um : unset.toNat = 18446744073709551615 := by decide
    unfold deadline
    rw [Option.getD_none, lm, um, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

private theorem contribution_reference (u : Cpu) (r : Recovery)
    (space : Space) (i : Fin 3) (index : BitVec.ofNat 64 i.val = space.id)
    (flight : (atIndex u i).mem.readSize .q (probeSpace (atIndex u i) + spaceFlightOffset) =
      (r.space space).inFlight)
    (sent : (atIndex u i).mem.readSize .q (probeSpace (atIndex u i) + spaceSentOffset) =
      (r.space space).lastSent)
    (flags : u.mem.readSize .q (u.regs.rbx + flagsOffset) = r.flags)
    (words : periodWords (atIndex u i) false = ⟨space.id, r.smooth, r.variance, r.delay, r.backoff⟩) :
    probeContribution (atIndex u i) = flightDeadline r space := by
  have eligible : probeEligible (atIndex u i) ↔
      ¬((r.space space).inFlight = 0 ∨ (space = .application ∧ r.confirmed = false)) := by
    unfold probeEligible
    rw [flight]
    change (_ ∧ (BitVec.ofNat 64 i.val ≠ 2#64 ∨ handshakeBit (u.mem.readSize .q (u.regs.rbx + flagsOffset)) = true)) ↔ _
    rw [index, flags]
    cases space <;> simp [Space.id, handshakeBit, Recovery.confirmed, not_or, Bool.not_eq_false, and_comm]
  have value : probeValue (atIndex u i) = probeDeadline r space (r.space space).lastSent := by
    rw [deadline_period_uncapped, probeValue, sent, words]
    rfl
  unfold probeContribution flightDeadline
  by_cases h : (r.space space).inFlight = 0 ∨ space = .application ∧ r.confirmed = false
  · rw [if_pos h, if_neg (fun yes => eligible.mp yes h)]
  · rw [if_neg h, if_pos (eligible.mpr h), value]

theorem clockWord (s u : Cpu) (sp : u.regs.rsp = s.regs.rsp - 56)
    (spills : ∀ a n, apart a n (timerStack s) 24 → ∀ i, i < n →
      u.mem.read (address a i) = (entrySpills s).read (address a i)) :
    periodOriginAddress true u = s.regs.rsi := by
  have frame : periodFrame u = timerStack s := by unfold periodFrame timerStack; rw [sp]; bv_omega
  have same : u.mem.readSize .q (savedClockAddress u) = (entrySpills s).readSize .q (savedClockAddress u) := by
    apply Mem.readN_congr
    exact spills _ _ (frame ▸ saved_clock_outside_scratch u)
  change u.mem.readSize .q (savedClockAddress u) = s.regs.rsi
  rw [same, savedClockAddress, sp]
  unfold entrySpills
  exact read_write_word _ _ _

private theorem choose_correct (s u : Cpu)
    (conn : u.regs.rbx = s.regs.rdi) (loss : u.regs.r12 = initialLoss s)
    (clock : periodOriginAddress true u = s.regs.rsi)
    (word : ∀ off ∈ readSlots s.regs.rdi, u.mem.readSize .q off = s.mem.readSize .q off)
    (now : u.mem.readSize .q s.regs.rsi = s.mem.readSize .q s.regs.rsi) :
    postLossDeadline u = choose (originalInputs s) := by
  let r := (originalInputs s).recovery
  have flag : u.mem.readSize .q (u.regs.rbx + flagsOffset) = r.flags :=
    conn.symm ▸ word _ (by simp [readSlots, connectionReadSlots])
  have state : u.mem.readSize .q (u.regs.rbx + stateOffset) = r.state :=
    conn.symm ▸ word _ (by simp [readSlots, connectionReadSlots])
  have role : u.mem.readSize .q (u.regs.rbx + roleOffset) = r.role :=
    conn.symm ▸ word _ (by simp [readSlots, connectionReadSlots])
  have words (i : Val) : (⟨i, u.mem.readSize .q (u.regs.rbx + smoothOffset),
      u.mem.readSize .q (u.regs.rbx + varianceOffset), u.mem.readSize .q (u.regs.rbx + delayOffset),
      u.mem.readSize .q (u.regs.rbx + countOffset)⟩ : Quic.PTOPeriodUncapped.PublicWords) =
      ⟨i, r.smooth, r.variance, r.delay, r.backoff⟩ := by
    rw [conn, word _ (by simp [readSlots, connectionReadSlots] : s.regs.rdi + smoothOffset ∈ _),
      word _ (by simp [readSlots, connectionReadSlots] : s.regs.rdi + varianceOffset ∈ _),
      word _ (by simp [readSlots, connectionReadSlots] : s.regs.rdi + delayOffset ∈ _),
      word _ (by simp [readSlots, connectionReadSlots] : s.regs.rdi + countOffset ∈ _)]
    rfl
  let idx : Space → Fin 3 := fun sp => match sp with | .initial => 0 | .handshake => 1 | .application => 2
  have idxId (k : Space) : BitVec.ofNat 64 (idx k).val = k.id := by cases k <;> rfl
  have selected (k : Space) : probeSpace (atIndex u (idx k)) = Quic.SetLossTimer.spaceBase s.regs.rdi k := by
    simp only [probeSpace, atIndex, conn, idxId]
    cases k <;> rfl
  have pick (k : Space) : probeContribution (atIndex u (idx k)) = flightDeadline r k := by
    apply contribution_reference u r k (idx k) (idxId k)
    · rw [selected _]
      exact word _ (by cases k <;> simp [readSlots, connectionReadSlots])
    · rw [selected _]
      exact word _ (by cases k <;> simp [readSlots, connectionReadSlots])
    · exact flag
    · unfold periodWords callIndex
      simp only [Bool.false_eq_true, if_false, atIndex, idxId]
      exact words k.id
  have probes : probeMinimum u = earlier (flightDeadline r .application)
      (earlier (flightDeadline r .handshake) (flightDeadline r .initial)) := by
    change earlier (probeContribution (atIndex u (idx .application)))
      (earlier (probeContribution (atIndex u (idx .handshake))) (probeContribution (atIndex u (idx .initial)))) = _
    rw [pick .application, pick .handshake, pick .initial]
  have early : earlyCommit u ↔ initialLoss s ≠ unset ∨ 3 ≤ r.state.toNat := by
    unfold earlyCommit
    change _ ∨ 3 ≤ (u.mem.readSize .q (u.regs.rbx + stateOffset)).toNat ↔ _
    rw [loss, state]
  let i := originalInputs s
  have rx : creditRead u = i.received := by
    unfold creditRead
    rw [conn]
    exact word _ (by simp [readSlots])
  have tx : creditSent u = i.transmitted := by
    unfold creditSent
    rw [conn]
    exact word _ (by simp [readSlots])
  have bit (v : Val) : v &&& (32 : Val) = 0 ↔ v.getLsbD 5 = false := by
    constructor
    · intro h
      have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 5) h
      simpa using atBit
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have mask : (BitVec.ofNat 64 (2^5)).getLsbD j = decide (5 = j) := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        simp [hj]
      change (v &&& BitVec.ofNat 64 (2^5)).getLsbD j = _
      rw [BitVec.getLsbD_and, mask]
      by_cases e : 5 = j
      · subst j; simpa using h
      · simp [e]
  have credit : creditBlocked u ↔ amplificationBlocked i := by
    unfold creditBlocked needsCredit amplificationBlocked
    change (u.mem.readSize .q (u.regs.rbx + roleOffset) ≠ 0 ∧
      (u.mem.readSize .q (u.regs.rbx + flagsOffset) &&& (32 : Val)) = 0) ∧ _ ↔ _
    rw [role, flag, rx, tx, bit]
    exact and_assoc
  have ack : u.mem.readSize .q (u.regs.rbx + 856) = i.largestHandshakeAck := by
    rw [conn]
    have address : s.regs.rdi + (856 : Val) =
        Quic.SetLossTimer.spaceBase s.regs.rdi .handshake + handshakeAckOffset := by
      change s.regs.rdi + 856#64 = s.regs.rdi + 840#64 + 16#64
      bv_omega
    rw [address]
    exact word _ (List.mem_append_right _ (by simp))
  have appFlight : u.mem.readSize .q (probeSpace (atIndex u 2) + 488) = (r.space .application).inFlight := by
    change u.mem.readSize .q (probeSpace (atIndex u (idx .application)) + spaceFlightOffset) = _
    rw [selected .application]
    exact word _ (by simp [readSlots, connectionReadSlots])
  have anti : canProbe (withMin u (probeMinimum u)) ↔
      probeMinimum u = unset ∧ (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i := by
    unfold canProbe withMin peerCompletedValidation
    change probeMinimum u = unset ∧ u.mem.readSize .q (probeSpace (atIndex u 2) + 488) = 0 ∧
      u.mem.readSize .q (u.regs.rbx + roleOffset) = 0 ∧
      (u.mem.readSize .q (u.regs.rbx + flagsOffset) &&& (8 : Val)) = 0 ∧
      u.mem.readSize .q (u.regs.rbx + 856) = unset ↔ _
    rw [role, flag, ack, appFlight]
    have confirmed : (r.flags &&& (8 : Val)) = 0 ↔ r.confirmed = false := by
      unfold Recovery.confirmed
      generalize r.flags = v
      constructor
      · intro h
        have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 3) h
        simpa using atBit
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have mask : (BitVec.ofNat 64 (2^3)).getLsbD j = decide (3 = j) := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          simp [hj]
        change (v &&& BitVec.ofNat 64 (2^3)).getLsbD j = _
        rw [BitVec.getLsbD_and, mask]
        by_cases e : 3 = j
        · subst j; simpa using h
        · simp [e]
    rw [confirmed]
    simp only [not_or, Classical.not_not, Bool.not_eq_true]
    constructor
    · rintro ⟨m, app, client, notConfirmed, noneAck⟩
      exact ⟨m, app, client, noneAck, notConfirmed⟩
    · rintro ⟨m, app, client, noneAck, notConfirmed⟩
      exact ⟨m, app, client, notConfirmed, noneAck⟩
  have fallback : deadline ((withMin u (probeMinimum u)).mem.readSize .q
      (periodOriginAddress true (withMin u (probeMinimum u))))
      ((Quic.PTOPeriodUncapped.result (periodWords (withMin u (probeMinimum u)) true)).2.getD unset).toNat =
      probeDeadline r .initial r.now := by
    rw [deadline_period_uncapped]
    change deadline (u.mem.readSize .q (periodOriginAddress true u))
      ((Quic.PTOPeriodUncapped.result ⟨0, u.mem.readSize .q (u.regs.rbx + smoothOffset),
        u.mem.readSize .q (u.regs.rbx + varianceOffset), u.mem.readSize .q (u.regs.rbx + delayOffset),
        u.mem.readSize .q (u.regs.rbx + countOffset)⟩).2.getD unset).toNat = _
    rw [clock, now, words 0]
    rfl
  rw [← scanSelection_equal]
  unfold postLossDeadline scanSelection antiDeadlineValue
  change (if earlyCommit u then u.regs.r12 else _) =
    (if initialLoss s ≠ unset ∨ 3 ≤ r.state.toNat then initialLoss s else _)
  simp only [early, loss, credit, anti, fallback]
  simp only [probes, RFC9002.probeMinimum]
  rfl

theorem frameSlots (s : Cpu)
    (h : apart s.regs.rdi connectionSize (timerStack s) 64) :
    ∀ off ∈ readSlots s.regs.rdi, apart off 8 (timerStack s) 64 := by
  have field (n : Nat) (fits : n+8 ≤ connectionSize) :
      apart (s.regs.rdi + BitVec.ofNat 64 n) 8 (timerStack s) 64 := by
    simpa only [BitVec.add_zero] using subApart h (i := n) (j := 0) (m := 8) (n := 64) fits (by decide)
  intro off member
  simp only [readSlots, connectionReadSlots, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    change apart (s.regs.rdi + 344#64 + 56#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 400 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 344#64 + 488#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 832 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 344#64 + 64#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 408 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 840#64 + 56#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 896 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 840#64 + 488#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 1328 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 840#64 + 64#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 904 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 1336#64 + 56#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 1392 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 1336#64 + 488#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 1824 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 1336#64 + 64#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 1400 (by decide)
  · rw [h]; exact field 8 (by decide)
  · rw [h]; exact field 16 (by decide)
  · rw [h]; exact field 72 (by decide)
  · rw [h]; exact field 2272 (by decide)
  · rw [h]; exact field 2280 (by decide)
  · rw [h]; exact field 2096 (by decide)
  · rw [h]; exact field 2296 (by decide)

  · rw [h]; exact field 2352 (by decide)
  · rw [h]; exact field 2360 (by decide)
  · rw [h]
    change apart (s.regs.rdi + 840#64 + 16#64) 8 (timerStack s) 64
    rw [BitVec.add_assoc]
    exact field 856 (by decide)

private theorem AllFetched.ofLinked {base : Val} {s t : Cpu} {trace : List Event}
    (run : LinkedFetched base s trace t) : AllFetched base s trace t := by
  induction run with
  | done => exact .done _
  | timer chunk _ ih => exact .timer chunk ih
  | space chunk _ ih => exact .space chunk ih

private theorem workspace_frame (s : Cpu) : periodFrame (entryWorkspace s) = timerStack s := by
  unfold periodFrame entryWorkspace timerStack
  change s.regs.rsp - 56 - 8 = s.regs.rsp - 64
  bv_omega

private theorem transferDispatch {base : Val} {s u : Cpu} {r w x : Val → Prop}
    (e : ExecutionEntry base s r w x)
    (live : u.ms = none) (pc : u.rip = base + 78) (sp : u.regs.rsp = s.regs.rsp - 56)
    (conn : u.regs.rbx = s.regs.rdi) (kept : ambient u = ambient s)
    (outside : ∀ a n, apart a n (timerStack s) 64 →
      ∀ i, i < n → u.mem.read (address a i) = s.mem.read (address a i))
    (clock : periodOriginAddress true u = s.regs.rsi) : DispatchEntry base u r w x := by
  have frame : periodFrame u = periodFrame (entryWorkspace s) := by unfold periodFrame entryWorkspace; rw [sp]
  have uImage : memoryImage base u.mem = image := by
    rw [← e.scan.timerImage]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (outside base image.length e.scan.timerFrame i (List.mem_range.mp hi))
  have leafImage : Quic.Space.X86_64.memoryImage (spaceBase base) u.mem = Quic.Space.Registered.image .linuxX86 := by
    rw [← e.scan.leafImage]
    unfold Quic.Space.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (outside (spaceBase base) 22 e.scan.leafFrame i (List.mem_range.mp hi))
  have ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) u.mem =
      Quic.PTOPeriodUncapped.X86_64.byteImage := by
    rw [← e.ptoImage]
    unfold Quic.PTOPeriodUncapped.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (outside (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length
      e.ptoFrame i (List.mem_range.mp hi))
  have dir : u.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) kept
  have probeEq (i : Fin 3) :
      probeSpace (atIndex u i) = probeSpace (atIndex (entryWorkspace s) i) := by
    simp only [probeSpace, atIndex, entryWorkspace, conn]
  have clockFrame : apart s.regs.rsi 8 (periodFrame u) 24 := by
    rw [frame, workspace_frame]
    simpa only [BitVec.add_zero] using subApart e.clockFrame (i := 0) (j := 0)
      (m := 8) (n := 24) (by decide) (by decide)
  exact {
    live := live
    pc := pc
    timerImage := uImage
    leafImage := leafImage
    leafFrame := frame.symm ▸ e.dispatch.leafFrame
    probePto := e.dispatch.probePto.transport live rfl sp conn dir uImage ptoImage
    antiPto := e.dispatch.antiPto.transport live rfl sp conn dir uImage ptoImage
    allFlight := by intro i; rw [probeEq, frame]; exact e.dispatch.allFlight i
    allSent := by intro i; rw [probeEq, frame]; exact e.dispatch.allSent i
    flagsFrame := by rw [conn, frame]; exact e.dispatch.flagsFrame
    ackFrame := by rw [conn, frame]; exact e.dispatch.ackFrame
    roleFrame := by rw [conn, frame]; exact e.dispatch.roleFrame
    clockFrame := clock.symm ▸ clockFrame
    spaceTarget := e.dispatch.spaceTarget
    spaceReturn := e.dispatch.spaceReturn
    tryPto := e.dispatch.tryPto
    skipPto := e.dispatch.skipPto
    again := e.dispatch.again
    statusTarget := e.dispatch.statusTarget
    ready := e.dispatch.ready
    addTarget := e.dispatch.addTarget
    doneTarget := e.dispatch.doneTarget
    creditFallthrough := e.dispatch.creditFallthrough
    commit := e.dispatch.commit }

private theorem saved_word_access (s : Cpu) (k : Nat) (beyond : 24 ≤ k) (small : k + 8 ≤ 72) :
    apart (timerStack s + BitVec.ofNat 64 k) 8 (timerStack s) 24 := by
  intro i hi j hj eq
  apply separateOffset (timerStack s) (i := 0) (j := k) (m := 24) (n := 8)
    beyond (by omega) j hj i hi
  simpa only [BitVec.add_zero] using eq.symm

private theorem spill_reads (s : Cpu) :
    let base := timerStack s
    (entrySpills s).readSize .q (base + 32) = s.regs.r13 ∧
    (entrySpills s).readSize .q (base + 40) = s.regs.r12 ∧
    (entrySpills s).readSize .q (base + 48) = s.regs.rbp ∧
    (entrySpills s).readSize .q (base + 56) = s.regs.rbx ∧
    (entrySpills s).readSize .q (base + 64) = s.mem.readSize .q s.regs.rsp := by
  let base := timerStack s
  have spill24 : s.regs.rsp - 56 + 16 = base + 24 := by unfold base timerStack; bv_omega
  have spill32 : s.regs.rsp - 32 = base + 32 := by unfold base timerStack; bv_omega
  have spill40 : s.regs.rsp - 24 = base + 40 := by unfold base timerStack; bv_omega
  have spill48 : s.regs.rsp - 16 = base + 48 := by unfold base timerStack; bv_omega
  have spill56 : s.regs.rsp - 8 = base + 56 := by unfold base timerStack; bv_omega
  have spill64 : s.regs.rsp = base + 64 := by unfold base timerStack; bv_omega
  have protect (i j : Nat) (separate : j+8 ≤ i) (fit : i+8 ≤ 72) :
      apart (base + BitVec.ofNat 64 i) 8 (base + BitVec.ofNat 64 j) 8 := by
    intro k hk l hl equal
    exact separateOffset base separate (by omega) l hl k hk equal.symm
  let m1 := s.mem.writeSize .q (base + 56) s.regs.rbx
  let m2 := m1.writeSize .q (base + 48) s.regs.rbp
  let m3 := m2.writeSize .q (base + 40) s.regs.r12
  let m4 := m3.writeSize .q (base + 32) s.regs.r13
  let m5 := m4.writeSize .q (base + 24) s.regs.rsi
  have stored : entrySpills s = m5 := by
    simp only [entrySpills, prologueStores, List.foldl_cons, List.foldl_nil,
      spill24, spill32, spill40, spill48, spill56]
    rfl
  have peel (m : Mem) (v : Val) (i j : Nat) (separate : j + 8 ≤ i) (fit : i+8 ≤ 72) :
      (m.writeSize .q (base + BitVec.ofNat 64 j) v).readSize .q (base + BitVec.ofNat 64 i) =
        m.readSize .q (base + BitVec.ofNat 64 i) :=
    stableWord _ _ _ _ (protect i j separate fit)
  change (entrySpills s).readSize .q (base + 32) = _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [stored]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (peel m4 _ 32 24 (by decide) (by decide)).trans (read_write_word _ _ _)
  · exact (peel m4 _ 40 24 (by decide) (by decide)).trans
      ((peel m3 _ 40 32 (by decide) (by decide)).trans (read_write_word _ _ _))
  · exact (peel m4 _ 48 24 (by decide) (by decide)).trans
      ((peel m3 _ 48 32 (by decide) (by decide)).trans
      ((peel m2 _ 48 40 (by decide) (by decide)).trans (read_write_word _ _ _)))
  · exact (peel m4 _ 56 24 (by decide) (by decide)).trans
      ((peel m3 _ 56 32 (by decide) (by decide)).trans
      ((peel m2 _ 56 40 (by decide) (by decide)).trans
      ((peel m1 _ 56 48 (by decide) (by decide)).trans (read_write_word _ _ _))))
  · exact (peel m4 _ 64 24 (by decide) (by decide)).trans
      ((peel m3 _ 64 32 (by decide) (by decide)).trans
      ((peel m2 _ 64 40 (by decide) (by decide)).trans
      ((peel m1 _ 64 48 (by decide) (by decide)).trans
      ((peel s.mem _ 64 56 (by decide) (by decide)).trans
        (congrArg (s.mem.readSize .q) spill64.symm)))))

theorem readSlotsForm (c : Val) : readSlots c =
  [c + 400, c + 832, c + 408, c + 896,
   c + 1328, c + 904, c + 1392, c + 1824,
   c + 1400, c + 8, c + 16, c + 72,
   c + 2272, c + 2280, c + 2096, c + 2296,
   c + 2352, c + 2360, c + 856] := by
  change [(c + 344) + 56, (c + 344) + 488, (c + 344) + 64, (c + 840) + 56,
   (c + 840) + 488, (c + 840) + 64, (c + 1336) + 56, (c + 1336) + 488,
   (c + 1336) + 64, c + 8, c + 16, c + 72,
   c + 2272, c + 2280, c + 2096, c + 2296,
   c + 2352, c + 2360, (c + 840) + 16] = _
  simp only [BitVec.add_assoc]
  rfl

theorem dispatch_schedule_congr {base : Val} {u t : Cpu}
    (stack : u.regs.rsp = t.regs.rsp) (conn : u.regs.rbx = t.regs.rbx) (loss : u.regs.r12 = t.regs.r12)
    (word : ∀ p ∈ savedClockAddress u :: periodOriginAddress true u :: readSlots u.regs.rbx, u.mem.readSize .q p = t.mem.readSize .q p) :
    dispatchSchedule base u = dispatchSchedule base t := by
  have field (off : Nat) (h : u.regs.rbx + BitVec.ofNat 64 off ∈ readSlots u.regs.rbx) :
      u.mem.readSize .q (u.regs.rbx + BitVec.ofNat 64 off) =
        t.mem.readSize .q (t.regs.rbx + BitVec.ofNat 64 off) := by
    rw [← conn]
    exact word _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have state : u.mem.readSize .q (u.regs.rbx + 8) = t.mem.readSize .q (t.regs.rbx + 8) := field 8 (by simp [readSlotsForm])
  have role : u.mem.readSize .q (u.regs.rbx + 16) = t.mem.readSize .q (t.regs.rbx + 16) := field 16 (by simp [readSlotsForm])
  have flags : u.mem.readSize .q (u.regs.rbx + 72) = t.mem.readSize .q (t.regs.rbx + 72) := field 72 (by simp [readSlotsForm])
  have ack : u.mem.readSize .q (u.regs.rbx + 856) = t.mem.readSize .q (t.regs.rbx + 856) := field 856 (by simp [readSlotsForm])
  have receive : u.mem.readSize .q (u.regs.rbx + 2352) = t.mem.readSize .q (t.regs.rbx + 2352) := field 2352 (by simp [readSlotsForm])
  have sent : u.mem.readSize .q (u.regs.rbx + 2360) = t.mem.readSize .q (t.regs.rbx + 2360) := field 2360 (by simp [readSlotsForm])
  have scale : u.mem.readSize .q (u.regs.rbx + 2272) = t.mem.readSize .q (t.regs.rbx + 2272) := field 2272 (by simp [readSlotsForm])
  have variance : u.mem.readSize .q (u.regs.rbx + 2280) = t.mem.readSize .q (t.regs.rbx + 2280) := field 2280 (by simp [readSlotsForm])
  have delay : u.mem.readSize .q (u.regs.rbx + 2096) = t.mem.readSize .q (t.regs.rbx + 2096) := field 2096 (by simp [readSlotsForm])
  have count : u.mem.readSize .q (u.regs.rbx + 2296) = t.mem.readSize .q (t.regs.rbx + 2296) := field 2296 (by simp [readSlotsForm])
  have early : earlyCommit u ↔ earlyCommit t := by
    unfold earlyCommit
    rw [loss, state]
  have gate : lossGateTrace base u = lossGateTrace base t := by
    simp only [lossGateTrace, loss, conn]
  have credit : needsCredit u ↔ needsCredit t := by
    unfold needsCredit
    rw [role, flags]
  have blocked : creditBlocked u ↔ creditBlocked t := by
    unfold creditBlocked creditRead creditSent
    rw [credit]
    change needsCredit t ∧ 3 * (u.mem.readSize .q (u.regs.rbx + 2352)).toNat <
      (u.mem.readSize .q (u.regs.rbx + 2360)).toNat + datagramSize ↔ _
    rw [receive, sent]
    rfl
  have creditSchedule : amplificationTrace base u = amplificationTrace base t := by
    unfold amplificationTrace creditPrefixTrace creditBodyTrace
    have roleSame := role
    rw [conn] at roleSame
    simp only [credit, roleSame, conn]
  have selected (i : Fin 3) : probeSpace (atIndex u i) = probeSpace (atIndex t i) := by
    simp only [probeSpace, atIndex, conn]
  have flight (i : Fin 3) :
      u.mem.readSize .q (probeSpace (atIndex u i) + spaceFlightOffset) =
        t.mem.readSize .q (probeSpace (atIndex t i) + spaceFlightOffset) := by
    rw [← selected i]
    apply word
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      have h := i.isLt
      simp only [Fin.ext_iff]
      omega
    rcases hi with rfl | rfl | rfl <;>
      simp [readSlotsForm, probeSpace, atIndex, BitVec.add_assoc, spaceFlightOffset,
        Quic.Space.Registered.result, Quic.Space.offset, Quic.Space.Registered.decodeIndex, Quic.Space.PacketNumberSpace.index]
  have origin (i : Fin 3) :
      u.mem.readSize .q (probeSpace (atIndex u i) + spaceSentOffset) =
        t.mem.readSize .q (probeSpace (atIndex t i) + spaceSentOffset) := by
    rw [← selected i]
    apply word
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      have h := i.isLt
      simp only [Fin.ext_iff]
      omega
    rcases hi with rfl | rfl | rfl <;>
      simp [readSlotsForm, probeSpace, atIndex, BitVec.add_assoc, spaceSentOffset,
        Quic.Space.Registered.result, Quic.Space.offset, Quic.Space.Registered.decodeIndex, Quic.Space.PacketNumberSpace.index]
  have eligible (i : Fin 3) : probeEligible (atIndex u i) ↔ probeEligible (atIndex t i) := by
    change (_ ∧ (BitVec.ofNat 64 i.val ≠ 2 ∨ handshakeBit (u.mem.readSize .q (u.regs.rbx + 72)) = true)) ↔ _
    have read : u.mem.readSize .q (probeSpace (atIndex u i) + spaceFlightOffset) =
        t.mem.readSize .q (probeSpace (atIndex t i) + spaceFlightOffset) := flight i
    rw [flags]
    exact and_congr (by exact not_congr (congrArg (· = (0 : Val)) read).to_iff) Iff.rfl
  have words (i : Fin 3) : periodWords (atIndex u i) false = periodWords (atIndex t i) false := by
    unfold periodWords callIndex
    dsimp only [atIndex]
    rw [show u.mem.readSize .q (u.regs.rbx + smoothOffset) = _ from scale,
      show u.mem.readSize .q (u.regs.rbx + varianceOffset) = _ from variance,
      show u.mem.readSize .q (u.regs.rbx + delayOffset) = _ from delay,
      show u.mem.readSize .q (u.regs.rbx + countOffset) = _ from count]
    rfl
  have value (i : Fin 3) : probeValue (atIndex u i) = probeValue (atIndex t i) := by
    have norm (a : Cpu) : probeValue (atIndex a i) =
        deadline (a.mem.readSize .q (probeSpace (atIndex a i) + spaceSentOffset))
          ((Quic.PTOPeriodUncapped.result (periodWords (atIndex a i) false)).2.getD unset).toNat := rfl
    rw [norm, norm, origin i, words i]
  have contribution (i : Fin 3) : probeContribution (atIndex u i) = probeContribution (atIndex t i) := by
    unfold probeContribution
    simp only [eligible, value]
  have scanStep (i : Fin 3) (m : Val) :
      probeIterationSchedule base (atMinimum u i m) = probeIterationSchedule base (atMinimum t i m) := by
    have norm (a : Cpu) : probeIterationSchedule base (atMinimum a i m) =
      (publicLookup base a.regs.rsp true ++ (publicLookupLeaf base a.regs.rsp ++
        publicProbeGate base a.regs.rsp a.regs.rbx (probeSpace (atIndex a i))
          (a.mem.readSize .q (probeSpace (atIndex a i) + spaceFlightOffset)) (BitVec.ofNat 64 i.val))) ++
      (if decide (probeEligible (atIndex a i)) then
        publicPeriodSchedule base false a.regs.rsp a.regs.rbx (probeSpace (atIndex a i) + spaceSentOffset)
          (a.mem.readSize .q (probeSpace (atIndex a i) + spaceSentOffset)) (periodWords (atIndex a i) false) else []) ++
      publicProbeAdvance base (decide (probeEligible (atIndex a i))) (probeValue (atIndex a i)) m := rfl
    rw [norm, norm]
    have exp : decide (probeEligible (atIndex u i)) = decide (probeEligible (atIndex t i)) := by
      by_cases yes : probeEligible (atIndex u i)
      · simp [yes, (eligible i).mp yes]
      · have no : ¬probeEligible (atIndex t i) := fun h => yes ((eligible i).mpr h)
        simp [yes, no]
    rw [exp, flight i, origin i, value i, words i, selected i, stack, conn]
  have scan : probeScanSchedule base u = probeScanSchedule base t := by
    simp only [probeScanSchedule, scanStep, contribution]
  have minimum : probeMinimum u = probeMinimum t := by simp only [probeMinimum, contribution]
  let a := withMin u (probeMinimum u)
  let b := withMin t (probeMinimum t)
  have sameFlight : u.mem.readSize .q (probeSpace (atIndex u 2) + 488) =
      t.mem.readSize .q (probeSpace (atIndex t 2) + 488) := flight 2
  have antiTest : canProbe a ↔ canProbe b := by
    unfold canProbe
    dsimp only [a, b, withMin]
    rw [minimum, sameFlight, role, flags, ack]
  have antiGate : antiEvents base a = antiEvents base b := by
    unfold antiEvents
    dsimp only [a, b, withMin]
    have roleSame := role
    have flagSame := flags
    rw [conn] at roleSame flagSame
    have flightSame := sameFlight
    rw [selected 2] at flightSame
    simp only [minimum, flightSame, roleSame, flagSame, selected 2, conn]
    rfl
  have clockPtr : periodOriginAddress true a = periodOriginAddress true b := by
    change u.mem.readSize .q (savedClockAddress u) = t.mem.readSize .q (savedClockAddress t)
    have same : savedClockAddress u = savedClockAddress t := by simp only [savedClockAddress, stack]
    rw [← same]
    exact word _ (by simp)
  have clockValue : a.mem.readSize .q (periodOriginAddress true a) =
      b.mem.readSize .q (periodOriginAddress true b) := by
    rw [← clockPtr]
    exact word (periodOriginAddress true u) (by simp)
  have antiWords : periodWords a true = periodWords b true := by
    unfold periodWords callIndex
    dsimp only [a, b, withMin]
    rw [show u.mem.readSize .q (u.regs.rbx + smoothOffset) = _ from scale,
      show u.mem.readSize .q (u.regs.rbx + varianceOffset) = _ from variance,
      show u.mem.readSize .q (u.regs.rbx + delayOffset) = _ from delay,
      show u.mem.readSize .q (u.regs.rbx + countOffset) = _ from count]
    rfl
  have anti : antiSchedule base a = antiSchedule base b := by
    unfold antiSchedule
    dsimp only
    rw [antiGate, clockValue, clockPtr, antiWords]
    by_cases take : canProbe a
    · rw [if_pos take, if_pos (antiTest.mp take)]
      simp only [a, b, withMin, stack, conn]
    · rw [if_neg take, if_neg (fun h => take (antiTest.mpr h))]
  unfold dispatchSchedule
  simp only [a, b] at anti
  simp only [gate, early, blocked, creditSchedule, scan, anti]

theorem execution_with_order :
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 370 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      ambient t = ambient s ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalInputs s) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 (s.regs.rdi + lossTimerOffset) 8 →
        t.mem.read a = s.mem.read a) ∧
      (∃ before, trace = before ++ terminalTrace base s ∧ before.length ≤ 362) ∧
      (∃ m : Mem, t.mem = m.writeSize .q (s.regs.rdi + lossTimerOffset) (choose (originalInputs s)) ∧
        ∀ a, apart a 1 (timerStack s) 64 → m.read a = s.mem.read a) ∧
      trace = timerSchedule base s := by
  intro base s r w x e
  obtain ⟨u, entryRun, _, entryBound, uPC, uLive, uSP, uConn, _, uLoss, entryFrame,
    entrySaved, uAmbient⟩ := entry_scan_with_schedule base s e.scan
  let entryTrace := entrySchedule base s
  have clock := clockWord s u uSP entrySaved
  have admitted := transferDispatch e uLive uPC uSP uConn uAmbient entryFrame clock
  have word (a : Val) (separate : apart a 8 (timerStack s) 64) :
      u.mem.readSize .q a = s.mem.readSize .q a := by
    apply Mem.readN_congr
    exact entryFrame a 8 separate
  have value := choose_correct s u uConn uLoss clock (fun a ha => word a (frameSlots s e.connFrame a ha))
    (word _ e.clockFrame)
  obtain ⟨v, middleRun, middleBound, vPC, vLive, vSP', vConn', candidate, vAmbient', middleFrame⟩ :=
    dispatch_schedule_equal base u r w x admitted
  have vSP := vSP'.trans uSP
  have vConn := vConn'.trans uConn
  have vCandidate := candidate.trans value
  have vAmbient := vAmbient'.trans uAmbient
  have originalFrame : periodFrame u = timerStack s := by unfold periodFrame timerStack; rw [uSP]; bv_omega
  let middleTrace := dispatchSchedule base u
  have sameMiddle : middleTrace = dispatchSchedule base (dispatchView s) := by
    apply dispatch_schedule_congr uSP uConn uLoss
    intro p member
    have fits : apart p 8 (periodFrame u) 24 := by
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | member
      · exact saved_clock_outside_scratch u
      · exact admitted.clockFrame
      · rw [uConn] at member
        rw [originalFrame]
        simpa only [BitVec.add_zero] using subApart (frameSlots s e.connFrame p member)
          (i := 0) (j := 0) (m := 8) (n := 24) (by decide) (by decide)
    apply Mem.readN_congr
    exact entrySaved p 8 (originalFrame ▸ fits)
  have middleOutside (p : Val) (n : Nat) (disjoint : apart p n (timerStack s) 24) :
      ∀ i, i < n → v.mem.read (address p i) = u.mem.read (address p i) :=
    middleFrame p n (originalFrame.symm ▸ disjoint)
  have narrow (p : Val) (n : Nat) (disjoint : apart p n (timerStack s) 64) :
      apart p n (timerStack s) 24 := by
    simpa only [BitVec.add_zero] using subApart disjoint (i := 0) (j := 0) (m := n)
      (n := 24) (by omega) (by decide)
  have outside (p : Val) (n : Nat) (disjoint : apart p n (timerStack s) 64) (i : Nat) (hi : i < n) :
      v.mem.read (address p i) = s.mem.read (address p i) :=
    (middleOutside p n (narrow p n disjoint) i hi).trans (entryFrame p n disjoint i hi)
  have vImage : memoryImage base v.mem = image := by
    rw [← e.scan.timerImage]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec
      (outside base image.length e.scan.timerFrame i (List.mem_range.mp hi))
  have saved (k : Nat) (room : 24 ≤ k) (fits : k + 8 ≤ 72) :
      v.mem.readSize .q (timerStack s + BitVec.ofNat 64 k) =
        (entrySpills s).readSize .q (timerStack s + BitVec.ofNat 64 k) := by
    let p := timerStack s + BitVec.ofNat 64 k
    have separate := saved_word_access s k room fits
    apply Mem.readN_congr
    intro i hi
    exact (middleOutside p 8 separate i hi).trans (entrySaved p 8 separate i hi)
  obtain ⟨r13Saved, r12Saved, rbpSaved, rbxSaved, returnSaved⟩ := spill_reads s
  have addr (k : Nat) : v.regs.rsp + BitVec.ofNat 64 k = timerStack s + BitVec.ofNat 64 (8+k) := by
    unfold timerStack
    rw [vSP, BitVec.ofNat_add]
    bv_omega
  have read13 : v.mem.readSize .q (v.regs.rsp + 24) = s.regs.r13 :=
    (congrArg (v.mem.readSize .q) (addr 24)).trans ((saved 32 (by decide) (by decide)).trans r13Saved)
  have read12 : v.mem.readSize .q (v.regs.rsp + 32) = s.regs.r12 :=
    (congrArg (v.mem.readSize .q) (addr 32)).trans ((saved 40 (by decide) (by decide)).trans r12Saved)
  have readBP : v.mem.readSize .q (v.regs.rsp + 40) = s.regs.rbp :=
    (congrArg (v.mem.readSize .q) (addr 40)).trans ((saved 48 (by decide) (by decide)).trans rbpSaved)
  have readBX : v.mem.readSize .q (v.regs.rsp + 48) = s.regs.rbx :=
    (congrArg (v.mem.readSize .q) (addr 48)).trans ((saved 56 (by decide) (by decide)).trans rbxSaved)
  have readReturn : v.mem.readSize .q (v.regs.rsp + 56) = s.mem.readSize .q s.regs.rsp :=
    (congrArg (v.mem.readSize .q) (addr 56)).trans ((saved 64 (by decide) (by decide)).trans returnSaved)
  have codeApart : apart base image.length (v.regs.rbx + 2304) 8 := by
    rw [vConn]
    exact e.deadlineCode
  have savedArea : v.regs.rsp + 24 = s.regs.rsp - 32 := by rw [vSP]; bv_omega
  have frameApart : apart (v.regs.rsp + 24) 40 (v.regs.rbx + 2304) 8 := by
    rw [savedArea, vConn]
    exact e.deadlineStack
  obtain ⟨finishTrace, t, finishRun, obs, mem, pc, alive, regs, survived⟩ :=
    finish_with_ambient base v vLive vPC vImage codeApart frameApart (by rw [readReturn]; exact e.returnTarget)
  have stack32 : v.regs.rsp + 24 = s.regs.rsp - 32 := savedArea
  have stack24 : v.regs.rsp + 32 = s.regs.rsp - 24 := by rw [vSP]; bv_omega
  have stack16 : v.regs.rsp + 40 = s.regs.rsp - 16 := by rw [vSP]; bv_omega
  have stack8 : v.regs.rsp + 48 = s.regs.rsp - 8 := by rw [vSP]; bv_omega
  have stack0 : v.regs.rsp + 56 = s.regs.rsp := by rw [vSP]; bv_omega
  have suffix : finishTrace = terminalTrace base s := by
    rw [obs, vConn, stack32, stack24, stack16, stack8, stack0]
    rfl
  refine ⟨_, t, ((AllFetched.ofLinked entryRun).append middleRun).append (.ofTimer finishRun), ?_,
    pc.trans readReturn, alive, ?_, ?_, ?_, ?_, ?_, ?_, survived.trans vAmbient, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have last : finishTrace.length = 8 := by rw [obs]; rfl
    omega
  · rw [regs, vSP]
    bv_omega
  · rw [regs]
  · rw [regs]
    exact readBX
  · rw [regs]
    exact readBP
  · rw [regs]
    exact read12
  · rw [regs]
    exact read13
  · rw [mem, vConn, vCandidate]
    exact read_write_word _ _ _
  · intro a awayStack awayDeadline
    rw [mem, vConn]
    have safe := awayDeadline 0 (by decide)
    have same := writeN_outside v.mem (s.regs.rdi + lossTimerOffset)
      a v.regs.r12 8 (by simpa only [BitVec.add_zero] using safe)
    have restored := outside a 1 awayStack 0 (by decide)
    have rest : v.mem.read a = s.mem.read a := by
      simpa only [address, BitVec.add_zero] using restored
    exact same.trans rest

  · refine ⟨entryTrace ++ middleTrace, ?_, ?_⟩
    · rw [suffix]
    · simp only [List.length_append, entryTrace, middleTrace]
      omega

  · refine ⟨v.mem, by rw [mem, vConn, vCandidate]; rfl, ?_⟩
    intro a apartFrame
    simpa only [address, BitVec.add_zero] using outside a 1 apartFrame 0 (by decide)
  · change entryTrace ++ middleTrace ++ finishTrace = timerSchedule base s
    rw [sameMiddle, suffix]
    rfl


theorem execution_equal : ExecutionExpected := by
  intro base s r w x entry
  obtain ⟨trace, t, fetched, timing, pc, live, sp, status, conn, bp, r12, r13, ambient, deadline, frame, _⟩ :=
    execution_with_order base s r w x entry
  exact ⟨trace, t, fetched, timing, pc, live, sp, status, conn, bp, r12, r13, ambient, deadline, frame⟩

theorem commit_order_equal : CommitOrderExpected := by
  intro base s r w x entry
  obtain ⟨trace, t, fetched, _, pc, live, sp, status, _, _, _, _, _, deadline, _, ⟨before, ordered, timing⟩, _⟩ :=
    execution_with_order base s r w x entry
  exact ⟨before, t, ordered ▸ fetched, timing, pc, live, sp, status, deadline⟩

end Quic.SetLossTimer.RFC9002.X86_64
