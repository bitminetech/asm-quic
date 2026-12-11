import Expected.QuicSetLossTimerX86_64CommitOrder
import Proofs.QuicSetLossTimerX86_64Dispatch
import Proofs.QuicSetLossTimerX86_64EntryScan
import Proofs.QuicSetLossTimerX86_64Finish
import Proofs.QuicSetLossTimerArithmetic

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart connectionSize Event smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address ambient)
open Quic.CloseTimer.X86_64 (subApart separateOffset read_write_word stableWord writeN_outside)

set_option maxRecDepth 4096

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
    rw [deadline_period, probeValue, sent, words]
    rfl
  unfold probeContribution flightDeadline
  by_cases h : (r.space space).inFlight = 0 ∨ space = .application ∧ r.confirmed = false
  · rw [if_pos h, if_neg (fun yes => eligible.mp yes h)]
  · rw [if_neg h, if_pos (eligible.mpr h), value]

private theorem clockWord (s u : Cpu) (sp : u.regs.rsp = s.regs.rsp - 56)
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
    (word : ∀ off ∈ connectionReadSlots s.regs.rdi, u.mem.readSize .q off = s.mem.readSize .q off)
    (now : u.mem.readSize .q s.regs.rsi = s.mem.readSize .q s.regs.rsi) :
    postLossDeadline u = choose (originalRecovery s) := by
  let r := originalRecovery s
  have flag : u.mem.readSize .q (u.regs.rbx + flagsOffset) = r.flags :=
    conn.symm ▸ word _ (by simp [connectionReadSlots])
  have state : u.mem.readSize .q (u.regs.rbx + stateOffset) = r.state :=
    conn.symm ▸ word _ (by simp [connectionReadSlots])
  have role : u.mem.readSize .q (u.regs.rbx + roleOffset) = r.role :=
    conn.symm ▸ word _ (by simp [connectionReadSlots])
  have words (i : Val) : (⟨i, u.mem.readSize .q (u.regs.rbx + smoothOffset),
      u.mem.readSize .q (u.regs.rbx + varianceOffset), u.mem.readSize .q (u.regs.rbx + delayOffset),
      u.mem.readSize .q (u.regs.rbx + countOffset)⟩ : Quic.PTOPeriod.PublicWords) =
      ⟨i, r.smooth, r.variance, r.delay, r.backoff⟩ := by
    rw [conn, word _ (by simp [connectionReadSlots] : s.regs.rdi + smoothOffset ∈ _),
      word _ (by simp [connectionReadSlots] : s.regs.rdi + varianceOffset ∈ _),
      word _ (by simp [connectionReadSlots] : s.regs.rdi + delayOffset ∈ _),
      word _ (by simp [connectionReadSlots] : s.regs.rdi + countOffset ∈ _)]
    rfl
  let idx : Space → Fin 3 := fun sp => match sp with | .initial => 0 | .handshake => 1 | .application => 2
  have idxId (k : Space) : BitVec.ofNat 64 (idx k).val = k.id := by cases k <;> rfl
  have selected (k : Space) : probeSpace (atIndex u (idx k)) = Quic.SetLossTimer.spaceBase s.regs.rdi k := by
    simp only [probeSpace, atIndex, conn, idxId]
    cases k <;> rfl
  have pick (k : Space) : probeContribution (atIndex u (idx k)) = flightDeadline r k := by
    apply contribution_reference u r k (idx k) (idxId k)
    · rw [selected]
      exact word _ (by cases k <;> simp [connectionReadSlots])
    · rw [selected]
      exact word _ (by cases k <;> simp [connectionReadSlots])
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
  have anti : antiEligible (withMin u (probeMinimum u)) ↔
      probeMinimum u = unset ∧ r.role = 0#64 ∧ r.confirmed = false := by
    unfold antiEligible withMin
    change probeMinimum u = unset ∧ u.mem.readSize .q (u.regs.rbx + roleOffset) = 0#64 ∧
      _ ↔ _
    rw [role, flag]
    rfl
  have fallback : deadline ((withMin u (probeMinimum u)).mem.readSize .q
      (periodOriginAddress true (withMin u (probeMinimum u))))
      ((Quic.PTOPeriod.result (periodWords (withMin u (probeMinimum u)) true)).2.getD unset).toNat =
      probeDeadline r .initial r.now := by
    rw [deadline_period]
    change deadline (u.mem.readSize .q (periodOriginAddress true u))
      ((Quic.PTOPeriod.result ⟨0, u.mem.readSize .q (u.regs.rbx + smoothOffset),
        u.mem.readSize .q (u.regs.rbx + varianceOffset), u.mem.readSize .q (u.regs.rbx + delayOffset),
        u.mem.readSize .q (u.regs.rbx + countOffset)⟩).2.getD unset).toNat = _
    rw [clock, now, words 0]
    rfl
  unfold postLossDeadline choose antiDeadlineValue
  change (if earlyCommit u then u.regs.r12 else _) =
    (if initialLoss s ≠ unset ∨ 3 ≤ r.state.toNat then initialLoss s else _)
  by_cases lost : earlyCommit u
  · rw [if_pos lost, if_pos (early.mp lost), loss]
  · rw [if_neg lost, if_neg (fun yes => lost (early.mpr yes))]
    let minimum := earlier (flightDeadline r .application)
      (earlier (flightDeadline r .handshake) (flightDeadline r .initial))
    change _ = (if minimum = unset ∧ r.role = 0#64 ∧ r.confirmed = false then
      probeDeadline r .initial r.now else minimum)
    by_cases armed : antiEligible (withMin u (probeMinimum u))
    · rw [if_pos armed]
      have selected := anti.mp armed
      have reference : minimum = unset ∧ r.role = 0#64 ∧ r.confirmed = false := by
        simpa only [probes] using selected
      rw [if_pos reference]
      exact fallback
    · rw [if_neg armed]
      have selected : ¬(probeMinimum u = unset ∧ r.role = 0#64 ∧ r.confirmed = false) :=
        fun yes => armed (anti.mpr yes)
      have reference : ¬(minimum = unset ∧ r.role = 0#64 ∧ r.confirmed = false) := by
        simpa only [probes] using selected
      rw [if_neg reference]
      exact probes

private theorem frameSlots (s : Cpu)
    (h : apart s.regs.rdi connectionSize (timerStack s) 64) :
    ∀ off ∈ connectionReadSlots s.regs.rdi, apart off 8 (timerStack s) 64 := by
  have field (n : Nat) (fits : n+8 ≤ connectionSize) :
      apart (s.regs.rdi + BitVec.ofNat 64 n) 8 (timerStack s) 64 := by
    simpa only [BitVec.add_zero] using subApart h (i := n) (j := 0) (m := 8) (n := 64) fits (by decide)
  intro off member
  simp only [connectionReadSlots, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  have ptoImage : Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) u.mem =
      Quic.PTOPeriod.X86_64.byteImage := by
    rw [← e.ptoImage]
    unfold Quic.PTOPeriod.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (outside (ptoBase base) Quic.PTOPeriod.X86_64.byteImage.length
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

theorem execution_with_order :
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 351 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      ambient t = ambient s ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalRecovery s) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 (s.regs.rdi + lossTimerOffset) 8 →
        t.mem.read a = s.mem.read a) ∧
      (∃ before, trace = before ++ terminalTrace base s ∧ before.length ≤ 343) ∧
      (∃ m : Mem, t.mem = m.writeSize .q (s.regs.rdi + lossTimerOffset) (choose (originalRecovery s)) ∧
        ∀ a, apart a 1 (timerStack s) 64 → m.read a = s.mem.read a) := by
  intro base s r w x e
  obtain ⟨entryTrace, u, entryRun, _, entryBound, uPC, uLive, uSP, uConn, _, uLoss, entryFrame,
    entrySaved, uAmbient⟩ := entry_scan_with_frame base s e.scan
  have clock := clockWord s u uSP entrySaved
  have admitted := transferDispatch e uLive uPC uSP uConn uAmbient entryFrame clock
  have word (a : Val) (separate : apart a 8 (timerStack s) 64) :
      u.mem.readSize .q a = s.mem.readSize .q a := by
    apply Mem.readN_congr
    exact entryFrame a 8 separate
  have value := choose_correct s u uConn uLoss clock (fun a ha => word a (frameSlots s e.connFrame a ha))
    (word _ e.clockFrame)
  obtain ⟨middleTrace, v, middleRun, middleBound, vPC, vLive, vSP', vConn', candidate, vAmbient', middleFrame⟩ :=
    dispatch_equal base u r w x admitted
  have vSP := vSP'.trans uSP
  have vConn := vConn'.trans uConn
  have vCandidate := candidate.trans value
  have vAmbient := vAmbient'.trans uAmbient
  have originalFrame : periodFrame u = timerStack s := by unfold periodFrame timerStack; rw [uSP]; bv_omega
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
  refine ⟨_, t, ((AllFetched.ofLinked entryRun).append middleRun).append (.ofTimer finishRun), ?_,
    pc.trans readReturn, alive, ?_, ?_, ?_, ?_, ?_, ?_, survived.trans vAmbient, ?_, ?_, ?_, ?_⟩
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

  · have stack32 : v.regs.rsp + 24 = s.regs.rsp - 32 := savedArea
    have stack24 : v.regs.rsp + 32 = s.regs.rsp - 24 := by rw [vSP]; bv_omega
    have stack16 : v.regs.rsp + 40 = s.regs.rsp - 16 := by rw [vSP]; bv_omega
    have stack8 : v.regs.rsp + 48 = s.regs.rsp - 8 := by rw [vSP]; bv_omega
    have stack0 : v.regs.rsp + 56 = s.regs.rsp := by rw [vSP]; bv_omega
    have suffix : finishTrace = terminalTrace base s := by
      rw [obs, vConn, stack32, stack24, stack16, stack8, stack0]
      rfl
    refine ⟨entryTrace ++ middleTrace, ?_, ?_⟩
    · rw [suffix]
    · simp only [List.length_append]
      omega

  · refine ⟨v.mem, by rw [mem, vConn, vCandidate]; rfl, ?_⟩
    intro a apartFrame
    simpa only [address, BitVec.add_zero] using outside a 1 apartFrame 0 (by decide)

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

end Quic.SetLossTimer.X86_64
