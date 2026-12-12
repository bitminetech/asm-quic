import Proofs.QuicRxLimitsX86_64Run

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

private theorem leMatch (a b : Word) : (a ≤ b) = ¬ b < a := by
  apply propext
  change a.toNat ≤ b.toNat ↔ ¬ b.toNat < a.toNat
  omega

private theorem noFinal_max (a : Word) : ¬ noFinal < a := by
  change ¬ (18446744073709551615#64).toNat < a.toNat
  have h := a.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

private theorem write_stack (os : OS) (p : Public) (g : Geometry os.profile p) (m : Mem)
    (a : Address) (v : Word)
    (whereAt : Fits p.buffers.streamRegion a 8 ∨ Fits p.buffers.connectionRegion a 8 ∨
      Fits p.buffers.outputRegion a 8) :
    (m.writeSize .q a v).readSize .q p.stack = m.readSize .q p.stack := by
  have hs := (List.pairwise_cons.mp g.separate).1 ⟨p.stack, os.profile.stack⟩ (by simp)
  have hc := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    ⟨p.stack, os.profile.stack⟩ (by simp)
  have ho := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp g.separate).2).2).2).1 ⟨p.stack, os.profile.stack⟩ (by simp)
  have size : os.profile.stack = 8 := by cases os <;> rfl
  apply wordOther
  intro i hi j hj equal
  have contained : (Region.mk p.stack os.profile.stack).Contains (address p.stack i) :=
    inside_offset _ g.stackValid (by simpa [size] using hi)
  rcases whereAt with st | co | out
  · exact hs _ (fits_contains _ g.streamValid st hj) (equal ▸ contained)
  · exact hc _ (fits_contains _ g.connectionValid co hj) (equal ▸ contained)
  · exact ho _ (fits_contains _ g.outputValid out hj) (equal ▸ contained)

private theorem stack_stable (os : OS) (l : Load os.profile) (s : Cpu)
    (h : Loaded os l s) :
    ∀ (m : Mem) (v : Word),
      (m.writeSize .q (address s.regs.rdi 320) v).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp ∧
      (m.writeSize .q (address s.regs.rdi 328) v).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp ∧
      (m.writeSize .q (address s.regs.rsi 2136) v).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp ∧
      (m.writeSize .q s.regs.rcx v).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp := by
  let p := publicKey (os := os) l s
  let g := h.geometry
  intro m v
  refine ⟨write_stack os p g m _ _ (Or.inl ?_), write_stack os p g m _ _ (Or.inl ?_),
    write_stack os p g m _ _ (Or.inr (Or.inl ?_)), write_stack os p g m _ _ (Or.inr (Or.inr ?_))⟩
  · exact fits_offset p.buffers.streamRegion g.streamValid (off := 320) (by change 320+8 ≤ 352; decide) (by decide)
  · exact fits_offset p.buffers.streamRegion g.streamValid (off := 328) (by change 328+8 ≤ 352; decide) (by decide)
  · exact fits_offset p.buffers.connectionRegion g.connectionValid (off := 2136) (by change 2136+8 ≤ 2520; decide) (by decide)
  · simpa [address] using (fits_offset p.buffers.outputRegion g.outputValid
      (off := 0) (w := 8) (by change 0+8 ≤ 8; decide) (by decide))

private theorem valid_end_ne_final (a : Word) (h : ¬ (4611686018427387904#64 : Word) ≤ a) :
    a ≠ noFinal := by
  intro eq
  subst a
  exact h (by decide)

private theorem totalOrder (a b c : Word) : a - b + c = c + (a - b) :=
  BitVec.add_comm _ _

private theorem cmp_e_sentinel (a : Word) (f : Flags) :
    Cc.e.eval (Flags.sub .q a (18446744073709551615#64) f) = decide (a = noFinal) :=
  cmp_e a noFinal f

macro "unfold_rx_path" : tactic =>
  `(tactic| simp only [route, finalPath, finishCheck, creditPath, successTail, flowExit,
    finalExit, tail, wordOutcome, modifiedMemory, List.cons_append, List.nil_append])

macro "simplify_rx_plan" : tactic =>
  `(tactic| simp [Plan, along, scalar, cmp, logic, load, reg, write, store, branch, atPC, returned,
    expectedObservation, encodings, observe, fetchWidth, Ea.addr, Ea.offset, Scale.toVal,
    Regs.get, Regs.set, Cpu.undefBit, Decision.transportError, site, offsets, status, noFinal_max, -cmp_e, cmp_e_sentinel,
    violatesFinal, exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
    -BitVec.not_le, -BitVec.not_lt, totalOrder, address, *])

private theorem checked_path_0 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : exceedsEnd (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_1 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : (publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_2 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : (publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_3 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)
    (carry : wrapped (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_4 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_5 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_6 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : (publicKey (os := os) l s).request.declaresFinal = 0)
    (stream : ¬ ((publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset))
    (advance : ¬ (advances (publicKey (os := os) l s).state (publicKey (os := os) l s).request)) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_7 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_8 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : (publicKey (os := os) l s).state.streamFinal = noFinal)
    (regress : ¬ (regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request))
    (stream : (publicKey (os := os) l s).state.streamMax < (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_9 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_10 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_11 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_12 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_13 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : (publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_14 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
    (outside : ¬ (exceedsEnd (publicKey (os := os) l s).request))
    (past : ¬ ((publicKey (os := os) l s).state.streamFinal < (publicKey (os := os) l s).request.endOffset))
    (terminal : ¬ ((publicKey (os := os) l s).request.declaresFinal = 0))
    (unset : ¬ ((publicKey (os := os) l s).state.streamFinal = noFinal))
    (mismatch : ¬ ((publicKey (os := os) l s).state.streamFinal ≠ (publicKey (os := os) l s).request.endOffset))
    (regress : regressed (publicKey (os := os) l s).state (publicKey (os := os) l s).request) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_15 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_16 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_17 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_18 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

private theorem checked_path_19 (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s)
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
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
  have pc := h.pc
  have ret := h.returnWord
  have stack320 (m : Mem) (v : Word) := (stack_stable os l s h m v).1
  have stack328 (m : Mem) (v : Word) := (stack_stable os l s h m v).2.1
  have stackConn (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.1
  have stackOut (m : Mem) (v : Word) := (stack_stable os l s h m v).2.2.2
  let p := publicKey (os := os) l s
  let v := p.state
  let r := p.request
  change Plan p (route v r) s (along p s (route v r)) ∧
    (along p s (route v r)).rip = returnPC l ∧
    (along p s (route v r)).regs.rax = status ∧
    (along p s (route v r)).regs.rsp = s.regs.rsp + 8 ∧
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
                      connectionMaxOffset, address, BitVec.add_zero,
                      exceedsEnd, regressed, advances, wrapped, wrappedTotal, delta,
                      -BitVec.not_le, -BitVec.not_lt] at *
  simplify_rx_plan

theorem closed_plan (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    let p := publicKey (os := os) l s
    let rows := route p.state p.request
    let t := along p s rows
    Plan p rows s t ∧ t.rip = returnPC l ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = modifiedMemory p s.mem := by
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

end Quic.RxLimits.X86_64
