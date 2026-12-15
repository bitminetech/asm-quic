import Proofs.QuicRangesAddRISCV64Suffix
import Proofs.QuicRangesAddOrder

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

theorem active_pick (c : Invocation) (i : Nat) (hi : i < activeCount c) :
    (active (bytes c c.state) c.list.toNat)[i]? = some (row c i) := by
  have hr : i < (List.range (activeCount c)).length := by simpa only [List.length_range] using hi
  have pick : (List.range (activeCount c))[i]? = some i := by
    rw [List.getElem?_eq_getElem hr, List.getElem_range]
  simp only [active, List.getElem?_map, show
    RangesRemove.count (bytes c c.state) c.list.toNat = activeCount c from rfl, pick, Option.map_some, row]

theorem active_pick_append (c : Invocation) (front rest : List Interval)
    (split : active (bytes c c.state) c.list.toNat = front ++ rest)
    (j : Nat) (hi : j < rest.length) :
    (rest[j]?) = some (row c (front.length+j)) := by
  have h := active_length (bytes c c.state) c.list.toNat
  change (active (bytes c c.state) c.list.toNat).length = activeCount c at h
  rw [split, List.length_append] at h
  have pick := active_pick c (front.length+j) (by omega)
  rw [split, List.getElem?_append_right (by omega), show front.length+j - front.length = j by omega] at pick
  exact pick

private theorem mergeFold_of_rows (c : Invocation) (rs : List Interval) (j : Nat) (acc : Interval)
    (which : ∀ n, n < rs.length → rs[n]? = some (row c (j+n))) :
    mergeFold c j acc rs.length = rs.foldl hull acc := by
  induction rs generalizing j acc with
  | nil => rfl
  | cons r rs ih =>
    have head := which 0 (by simp)
    simp only [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at head
    simp only [List.length_cons, List.foldl_cons, mergeFold, head]
    apply ih
    intro k hk
    have h := which (k+1) (by simp only [List.length_cons]; omega)
    rw [List.getElem?_cons_succ, show j+(k+1) = j+1+k by omega] at h
    exact h

def overlapTrace (load : Load .linuxRV) (c : Invocation) (first past : Nat) : List Obs :=
  let acc := hull (incoming c) (row c first)
  let n := past - (first+1)
  let splice : Splice := ⟨first, past, mergeFold c (first+1) acc n⟩
  mergeSetupTrace load c first ++ mergeSuffixTrace load c (first+1) acc n ++ spliceTrace load c splice

set_option maxHeartbeats 5000000 in
theorem overlap_complete (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (valid : validRequest c)
    (front : List Interval) (first : Interval) (middle tail : List Interval)
    (split : active (bytes c c.state) c.list.toNat = front ++ (first :: middle) ++ tail)
    (rowOrder : wellFormed (active (bytes c c.state) c.list.toNat))
    (touch : ∀ r ∈ first :: middle, r.start ≤ (incoming c).stop)
    (after : ∀ r ∈ tail, ((first :: middle).foldl hull (incoming c)).stop < r.start)
    (spliceEq : exactSplice (active (bytes c c.state) c.list.toNat) (incoming c) =
      ⟨front.length, front.length + (first :: middle).length, (first :: middle).foldl hull (incoming c)⟩)
    (sel : ScanSelected load c s front.length 66)
    (startReg : ScratchGPR.get s .a7 = some (row c front.length).start)
    (stopReg : ScratchGPR.get s .t0 = some (row c front.length).stop) :
    ∃ t, Chain (transition load) s (overlapTrace load c front.length (front.length + (first :: middle).length)) t ∧
      registered.complete load c t ∧ registered.abi load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  let i := front.length
  let acc := hull (incoming c) (row c i)
  let past := i + (first :: middle).length
  have pastEq : i+1+middle.length = past := by
    dsimp only [past, List.length_cons]
    omega
  have full := active_length (bytes c c.state) c.list.toNat
  change (active (bytes c c.state) c.list.toNat).length = activeCount c at full
  rw [split, List.length_append, List.length_append] at full
  have bound : past ≤ activeCount c := by dsimp only [past, i]; omega
  have frontFirst : active (bytes c c.state) c.list.toNat = front ++ ((first :: middle) ++ tail) := by
    rw [← List.append_assoc]
    exact split
  have firstRow : row c i = first := by
    have h := active_pick_append c front ((first :: middle) ++ tail) frontFirst 0 (by simp)
    simpa only [List.cons_append, List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] using h.symm
  have nextRows : ∀ j, j < middle.length → middle[j]? = some (row c (i+1+j)) := by
    intro j hj
    have h := active_pick_append c front ((first :: middle) ++ tail) frontFirst (j+1) (by simp; omega)
    rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hj,
      show front.length+(j+1) = i+1+j by dsimp only [i]; omega] at h
    exact h
  have leftOrder : ∀ r ∈ middle, first.stop < r.start := by
    have h := rowOrder.2
    rw [split, List.pairwise_append, List.pairwise_append, List.pairwise_cons] at h
    exact h.1.2.1.1
  have firstOrder : first.start ≤ first.stop := rowOrder.1 first (by rw [split]; simp)
  have accLower : acc.start ≤ first.start := by
    dsimp only [acc, hull]
    rw [firstRow]
    simp only [BitVec.le_def]
    split <;> omega
  have accUpper : (incoming c).stop ≤ acc.stop := by
    dsimp only [acc, hull]
    simp only [BitVec.le_def]
    split <;> omega
  have left : ∀ k, i+1 ≤ k → k < i+1+middle.length → acc.start ≤ (row c k).start := by
    intro k lo hi
    have h := nextRows (k - (i+1)) (by omega)
    rw [show i+1+(k - (i+1)) = k by omega] at h
    have lower := leftOrder (row c k) (List.mem_of_getElem? h)
    simp only [BitVec.le_def, BitVec.lt_def] at accLower firstOrder lower ⊢
    omega
  have right : ∀ k, i+1 ≤ k → k < i+1+middle.length → (row c k).start ≤ acc.stop := by
    intro k lo hi
    have h := nextRows (k - (i+1)) (by omega)
    rw [show i+1+(k - (i+1)) = k by omega] at h
    exact BitVec.le_trans (touch _ (List.mem_cons_of_mem _ (List.mem_of_getElem? h))) accUpper
  have foldEq : mergeFold c (i+1) acc middle.length = ((first :: middle).foldl hull (incoming c)) := by
    rw [mergeFold_of_rows c middle (i+1) acc nextRows]
    dsimp only [acc, List.foldl_cons]
    rw [firstRow]
  have last : i+1+middle.length = activeCount c ∨
      (mergeFold c (i+1) acc middle.length).stop < (row c (i+1+middle.length)).start := by
    by_cases ending : past = activeCount c
    · exact .inl (pastEq.trans ending)
    · rw [pastEq, foldEq]
      have tailEq : (tail[0]?) = some (row c past) := by
        have tailLen : 0 < tail.length := by dsimp only [past, i] at *; omega
        simpa only [Nat.add_zero, List.length_append] using active_pick_append c (front ++ (first :: middle)) tail split 0 tailLen
      exact .inr (after _ (List.mem_of_getElem? tailEq))
  obtain ⟨u, setup, uRegs⟩ := merge_setup load c s i input sel startReg stopReg
  obtain ⟨v, loop, vRegs, vBytes⟩ := merge_suffix load c u i (i+1) middle.length acc input valid uRegs
    (pastEq.symm ▸ bound) left right last
  let splice : Splice := ⟨i, past, mergeFold c (i+1) acc middle.length⟩
  rw [pastEq] at vRegs
  have firstPast : splice.first < splice.past := by dsimp only [splice, past, List.length_cons]; omega
  obtain ⟨t, finish, done, abi, statusEq, present, out⟩ :=
    splice_complete load c v splice input valid vRegs firstPast bound
  refine ⟨t, ?_, done, abi, present, ?_⟩
  · have eq : past - (i+1) = middle.length := by omega
    have chain := chain_join (chain_join setup loop) finish
    change Chain (transition load) s (overlapTrace load c i past) t
    unfold overlapTrace
    rw [eq]
    exact chain
  · have refEq : reference (bytes c c.state) c.list.toNat c.request.toNat =
        (0, splice.byteAfter (bytes c c.state) c.list.toNat (activeCount c)) := by
      unfold reference plan
      have countEq := active_length (bytes c c.state) c.list.toNat
      have cap : ¬ ((requestWord c 16).toNat ≠ 4 ∧ (requestWord c 16).toNat ≠ 6) := by
        rcases valid.1 with hg | hg <;> simp [hg]
      have length : (active (bytes c c.state) c.list.toNat).length = activeCount c := countEq
      have legal : ¬ ((requestAt (bytes c c.state) c.request.toNat).capacity ≠ 4 ∧
          (requestAt (bytes c c.state) c.request.toNat).capacity ≠ 6 ∨
          (requestAt (bytes c c.state) c.request.toNat).capacity < (active (bytes c c.state) c.list.toNat).length ∨
          (requestAt (bytes c c.state) c.request.toNat).incoming.stop <
            (requestAt (bytes c c.state) c.request.toNat).incoming.start) := by
        intro bad
        rcases bad with bad | bad | bad
        · exact cap bad
        · rw [length] at bad
          exact (Nat.not_lt_of_ge valid.2.1) bad
        · exact (Nat.not_lt_of_ge valid.2.2) bad
      have exactEq : exactSplice (active (bytes c c.state) c.list.toNat)
          (requestAt (bytes c c.state) c.request.toNat).incoming = splice := by
        change exactSplice _ (incoming c) = splice
        rw [spliceEq]
        exact congrArg (fun r => Splice.mk i past r) foldEq.symm
      rw [if_neg legal, exactEq, if_pos (.inl firstPast)]
      rfl

    rw [refEq, statusEq, out, vBytes]
    rfl

end Quic.RangesAdd.RISCV64
