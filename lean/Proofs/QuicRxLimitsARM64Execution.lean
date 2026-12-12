import Proofs.QuicRxLimitsARM64Walk

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 120

namespace Quic.RxLimits.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)

private theorem sum_cs_comm (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a b false).2 = decide (b+a < b) := by
  simpa only [BitVec.add_comm a b] using sum_cs a b

private theorem leMatch (a b : Word) : (a ≤ b) = ¬ b < a := by
  apply propext
  change a.toNat ≤ b.toNat ↔ ¬ b.toNat < a.toNat
  omega

private theorem noFinal_max (a : Word) : ¬ noFinal < a := by
  change ¬ (18446744073709551615#64).toNat < a.toNat
  have h := a.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

private theorem cmn_eq_literal (a : Word) :
    ConditionHolds .EQ (AddWithCarry64 a (1#64) false).2 = decide (a = noFinal) :=
  cmn_eq a

private theorem cmp_ne_rev (a b : Word) :
    ConditionHolds .NE (compare a b) = decide (b ≠ a) := by
  by_cases h : a = b
  · subst b
    simp [cmp_ne]
  · have reverse : b ≠ a := Ne.symm h
    simp [cmp_ne, h, reverse]

private theorem valid_end_ne_final (a : Word) (h : ¬ (4611686018427387904#64 : Word) ≤ a) :
    a ≠ noFinal := by
  intro eq
  subst a
  exact h (by decide)

macro "unfold_rx_path" : tactic =>
  `(tactic| simp only [route, finalPath, finishCheck, creditPath, successTail, flowExit,
    finalExit, tail, wordOutcome, modifiedMemory, List.cons_append, List.nil_append])

macro "simplify_rx_plan" : tactic =>
  `(tactic| simp [Plan, along, scalar, grant, expectedObservation, instructions, observation,
    evalAddrMode, State.setPC, State.setMem, State.setPState, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, use, address, write_keeps_grant,
    -sum_cs, sum_cs_comm, cmn_eq_literal, -cmp_ne, cmp_ne_rev, noFinal_max, Decision.transportError, site, status, violatesFinal, exceedsEnd,
    regressed, advances, wrapped, wrappedTotal, delta,
    -BitVec.not_le, -BitVec.not_lt, *])

private theorem checked_path_0 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : exceedsEnd (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change exceedsEnd r at outside
  unfold_rx_path
  simp only [if_pos outside, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_1 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : (publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change v.streamFinal < r.endOffset at past
  have verdict : violatesFinal v r := Or.inl past
  unfold_rx_path
  simp only [if_neg outside, if_pos past, if_pos verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_2 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : (publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change r.declaresFinal = 0 at terminal
  change v.streamMax < r.endOffset at stream
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.1 terminal)
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_pos terminal, if_pos stream, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_3 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change r.declaresFinal = 0 at terminal
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change wrapped v r at carry
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.1 terminal)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_pos terminal, if_neg stream, if_pos advance, if_pos carry, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_4 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : (publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change r.declaresFinal = 0 at terminal
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change v.connectionMax < wrappedTotal v r at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.1 terminal)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_pos terminal, if_neg stream, if_pos advance, if_neg carry, if_pos credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_5 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : ¬ ((publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change r.declaresFinal = 0 at terminal
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change ¬ (v.connectionMax < wrappedTotal v r) at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.1 terminal)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_pos terminal, if_neg stream, if_pos advance, if_neg carry, if_neg credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, credit, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_6 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : ¬ (advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change r.declaresFinal = 0 at terminal
  change ¬ (v.streamMax < r.endOffset) at stream
  change ¬ (advances v r) at advance
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.1 terminal)
  have replay := reduceAdvance advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_pos terminal, if_neg stream, if_neg advance, if_pos replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_7 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change regressed v r at regress
  have verdict : violatesFinal v r := Or.inr ⟨terminal, Or.inr regress⟩
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_pos regress, if_pos verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_8 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : (publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change ¬ (regressed v r) at regress
  change v.streamMax < r.endOffset at stream
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => e.1 unset) regress)
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_neg regress, if_pos stream, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_9 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change wrapped v r at carry
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => e.1 unset) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_neg regress, if_neg stream, if_pos advance, if_pos carry, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_10 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : (publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change v.connectionMax < wrappedTotal v r at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => e.1 unset) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_neg regress, if_neg stream, if_pos advance, if_neg carry, if_pos credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_11 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : ¬ ((publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change ¬ (v.connectionMax < wrappedTotal v r) at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => e.1 unset) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_neg regress, if_neg stream, if_pos advance, if_neg carry, if_neg credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, credit, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_12 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : ¬ (advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change v.streamFinal = noFinal at unset
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change ¬ (advances v r) at advance
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => e.1 unset) regress)
  have replay := reduceAdvance advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_pos unset, if_neg regress, if_neg stream, if_neg advance, if_pos replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_13 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : (publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change v.streamFinal ≠ r.endOffset at mismatch
  have verdict : violatesFinal v r := Or.inr ⟨terminal, Or.inl ⟨unset, mismatch⟩⟩
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_pos mismatch, if_pos verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_14 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change regressed v r at regress
  have verdict : violatesFinal v r := Or.inr ⟨terminal, Or.inr regress⟩
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_pos regress, if_pos verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_15 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : (publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change ¬ (regressed v r) at regress
  change v.streamMax < r.endOffset at stream
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => mismatch e.2) regress)
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_neg regress, if_pos stream, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_16 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change wrapped v r at carry
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => mismatch e.2) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_neg regress, if_neg stream, if_pos advance, if_pos carry, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_17 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : (publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change v.connectionMax < wrappedTotal v r at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => mismatch e.2) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_neg regress, if_neg stream, if_pos advance, if_neg carry, if_pos credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_18 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : ¬ (wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (credit : ¬ ((publicKey (os := os) l s).state.connectionMax < wrappedTotal (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change advances v r at advance
  change ¬ (wrapped v r) at carry
  change ¬ (v.connectionMax < wrappedTotal v r) at credit
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => mismatch e.2) regress)
  have replay := reduceCredit advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_neg regress, if_neg stream, if_pos advance, if_neg carry, if_neg credit, if_neg replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, carry, credit, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_19 (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : ¬ (advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  have read0 := h.requestRead 0 (by decide)
  have read1 := h.requestRead 8 (by decide)
  have readFinal := h.streamRead 328 (by decide)
  have readSeen := h.streamRead 320 (by decide)
  have readMax := h.streamRead 336 (by decide)
  have readConn := h.connectionRead 2136 (by decide)
  have readLimit := h.connectionRead 2128 (by decide)
  have wrSeen := h.streamWrite 320 (by decide)
  have wrFinal := h.streamWrite 328 (by decide)
  have wrConn := h.connectionWrite
  have output := h.outputWrite
  have pc := h.pc
  have ret := h.link
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).pc = returnPC l ∧
    (along p s (route v r)).readReg64 .x0 = status ∧
    (along p s (route v r)).mem = modifiedMemory p s.mem
  have reduceCredit (advanced : advances v r) : ¬ r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact fun h => h advanced
  have reduceAdvance (replay : ¬ advances v r) : r.endOffset ≤ v.streamSeen := by
    rw [leMatch]
    exact replay
  change ¬ (exceedsEnd r) at outside
  change ¬ (v.streamFinal < r.endOffset) at past
  change ¬ (r.declaresFinal = 0) at terminal
  change ¬ (v.streamFinal = noFinal) at unset
  change ¬ (v.streamFinal ≠ r.endOffset) at mismatch
  have validEnd : r.endOffset ≠ noFinal := valid_end_ne_final r.endOffset outside
  change ¬ (regressed v r) at regress
  change ¬ (v.streamMax < r.endOffset) at stream
  change ¬ (advances v r) at advance
  have verdict : ¬ violatesFinal v r := fun bad => bad.elim past (fun bad => bad.2.elim (fun e => mismatch e.2) regress)
  have replay := reduceAdvance advance
  unfold_rx_path
  simp only [if_neg outside, if_neg past, if_neg terminal, if_neg unset, if_neg mismatch, if_neg regress, if_neg stream, if_neg advance, if_pos replay, if_neg verdict, Outcome.decision, Outcome.state, Decision.noConfusion, true_or, false_or, true_and, false_and, and_false, if_true, if_false, List.cons_append, List.nil_append, terminal, stream, advance, ne_eq, not_true_eq_false, eq_self, and_true]
  simp [p, v, r, publicKey, buffers, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, State.readReg64, RegFile.read, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

theorem closed_plan (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.pc = returnPC l ∧ t.readReg64 .x0 = status ∧
      t.mem = modifiedMemory p s.mem := by
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  by_cases outside : exceedsEnd r
  · exact checked_path_0 os l s h outside
  · by_cases past : v.streamFinal < r.endOffset
    · exact checked_path_1 os l s h outside past
    · by_cases terminal : r.declaresFinal = 0
      · by_cases stream : v.streamMax < r.endOffset
        · exact checked_path_2 os l s h outside past terminal stream
        · by_cases advance : advances v r
          · by_cases carry : wrapped v r
            · exact checked_path_3 os l s h outside past terminal stream advance carry
            · by_cases credit : v.connectionMax < wrappedTotal v r
              · exact checked_path_4 os l s h outside past terminal stream advance carry credit
              · exact checked_path_5 os l s h outside past terminal stream advance carry credit
          · exact checked_path_6 os l s h outside past terminal stream advance
      · by_cases unset : v.streamFinal = noFinal
        · by_cases regress : regressed v r
          · exact checked_path_7 os l s h outside past terminal unset regress
          · by_cases stream : v.streamMax < r.endOffset
            · exact checked_path_8 os l s h outside past terminal unset regress stream
            · by_cases advance : advances v r
              · by_cases carry : wrapped v r
                · exact checked_path_9 os l s h outside past terminal unset regress stream advance carry
                · by_cases credit : v.connectionMax < wrappedTotal v r
                  · exact checked_path_10 os l s h outside past terminal unset regress stream advance carry credit
                  · exact checked_path_11 os l s h outside past terminal unset regress stream advance carry credit
              · exact checked_path_12 os l s h outside past terminal unset regress stream advance
        · by_cases mismatch : v.streamFinal ≠ r.endOffset
          · exact checked_path_13 os l s h outside past terminal unset mismatch
          · by_cases regress : regressed v r
            · exact checked_path_14 os l s h outside past terminal unset mismatch regress
            · by_cases stream : v.streamMax < r.endOffset
              · exact checked_path_15 os l s h outside past terminal unset mismatch regress stream
              · by_cases advance : advances v r
                · by_cases carry : wrapped v r
                  · exact checked_path_16 os l s h outside past terminal unset mismatch regress stream advance carry
                  · by_cases credit : v.connectionMax < wrappedTotal v r
                    · exact checked_path_17 os l s h outside past terminal unset mismatch regress stream advance carry credit
                    · exact checked_path_18 os l s h outside past terminal unset mismatch regress stream advance carry credit
                · exact checked_path_19 os l s h outside past terminal unset mismatch regress stream advance

end Quic.RxLimits.ARM64
