import Proofs.QuicRxLimitsRISCV64Symbolic

set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 125

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem view_path_3 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : (publicKey l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : wrapped (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view

theorem view_path_4 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : (publicKey l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : ¬ (wrapped (publicKey l s).state (publicKey l s).request))
    (credit : (publicKey l s).state.connectionMax < wrappedTotal (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view

theorem view_path_9 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : ¬ ((publicKey l s).request.declaresFinal = 0))
    (unset : (publicKey l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey l s).state (publicKey l s).request))
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : wrapped (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view

theorem view_path_10 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : ¬ ((publicKey l s).request.declaresFinal = 0))
    (unset : (publicKey l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey l s).state (publicKey l s).request))
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : ¬ (wrapped (publicKey l s).state (publicKey l s).request))
    (credit : (publicKey l s).state.connectionMax < wrappedTotal (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view

theorem view_path_16 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : ¬ ((publicKey l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey l s).state.streamFinal ≠ (publicKey l s).request.endOffset))
    (regress : ¬ (regressed (publicKey l s).state (publicKey l s).request))
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : wrapped (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view

theorem view_path_17 (l : Load .linuxRV) (s : Guest) (h : Loaded l s)
    (outside : ¬ (exceedsEnd (publicKey l s).request))
    (past : ¬ ((publicKey l s).state.streamFinal < (publicKey l s).request.endOffset))
    (terminal : ¬ ((publicKey l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey l s).state.streamFinal ≠ (publicKey l s).request.endOffset))
    (regress : ¬ (regressed (publicKey l s).state (publicKey l s).request))
    (stream : ¬ ((publicKey l s).state.streamMax < (publicKey l s).request.endOffset))
    (advance : advances (publicKey l s).state (publicKey l s).request)
    (carry : ¬ (wrapped (publicKey l s).state (publicKey l s).request))
    (credit : (publicKey l s).state.connectionMax < wrappedTotal (publicKey l s).state (publicKey l s).request) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := alongView l s (initialView l s) rows
    ViewPlan l s rows (initialView l s) ∧ t.pc = returnPC l ∧
      t.registers .x10 = some status ∧ (applyWrites s.machine t.writes).mem = (modifiedMachine p s).mem := by
  have streamPtr : Gpr.x10.get s.machine = some s.buffers.stream := h.atStream
  have connectionPtr : Gpr.x11.get s.machine = some s.buffers.connection := h.atConnection
  have requestPtr : Gpr.x12.get s.machine = some s.buffers.request := h.atRequest
  have outputPtr : Gpr.x13.get s.machine = some s.buffers.output := h.atOutput
  let p := publicKey l s
  let v := p.state
  let r := p.request
  change ViewPlan l s (route v r) (initialView l s) ∧
    (alongView l s (initialView l s) (route v r)).pc = returnPC l ∧
    (alongView l s (initialView l s) (route v r)).registers .x10 = some status ∧
    (applyWrites s.machine (alongView l s (initialView l s) (route v r)).writes).mem =
      (modifiedMachine p s).mem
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
  simp [p, v, r, publicKey, readRequest, readState, requestEndOffset,
                      requestFinalOffset, streamSeenOffset, streamFinalOffset, streamMaxOffset, connectionSeenOffset,
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_view


end Quic.RxLimits.RISCV64
