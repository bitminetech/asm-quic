import Proofs.QuicStreamReadRVChunk

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def retTrace (b : Word) (i : Nat) : List Access :=
  [plain b i 2, plain b (i+2) 2]

def loopTrace (l : Load .linuxRV) (s : Guest) (bound remaining link dst skip count : Word) : List Access :=
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  let next := read64 s (address k.arena link.toNat)
  let n := min count.toNat (len.toNat - skip.toNat)
  headerTrace l s bound remaining link ++
  if link = 0 then
    [plain l.actualEntry 178 2] ++ retTrace l.actualEntry (if remaining = 0 then 188 else 180)
  else if headerFits k.values.arenaExtent link.toNat then
    if _good : chunkFits k.values.arenaExtent link.toNat remaining.toNat
      (metadata (read64 s) k.arena link.toNat) then
      checkedTrace l.actualEntry (k.arena + link) dst skip count len n ++
        loopTrace l s bound (remaining-len) next (address dst n)
          (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 n)
    else retTrace l.actualEntry 180
  else retTrace l.actualEntry 180
termination_by remaining.toNat
decreasing_by
  have positive : 0 < len.toNat := _good.1
  have le : len.toNat ≤ remaining.toNat := _good.2.1
  rw [natSub _ _ le]
  omega

structure LoopResult (l : Load .linuxRV) (s : Guest) (m t : RAMMachine)
    (written : Nat) (abstract : Traversal) : Prop where
  info : Stable s t
  pc : t.regs.get? .PC = some (continuation l)
  status : reg t .x10 = if abstract.valid then 0#64 else 2#64
  bytes : ∀ i (hi : i < abstract.sourceOffsets.length),
    liveByte s t (address (destination (key l s)).base (written + i)) =
      liveByte s s.machine (address (key l s).arena abstract.sourceOffsets[i])
  untouched : ∀ a, (∀ i < abstract.sourceOffsets.length,
    a ≠ address (destination (key l s)).base (written + i)) → liveByte s t a = liveByte s m a

theorem headerRejected {l : Load .linuxRV} {s : Guest} {bound remaining link : Word}
    (extent : (key l s).values.arenaExtent = bound.toNat + 16) (nonnull : link ≠ 0)
    (bad : ¬ (headerFits (key l s).values.arenaExtent link.toNat ∧
      chunkFits (key l s).values.arenaExtent link.toNat remaining.toNat
        (metadata (read64 s) (key l s).arena link.toNat))) :
    headerExit l s bound remaining link = 180 := by
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  let next := read64 s (address k.arena link.toNat)
  change (if link = 0 then 178 else if (link &&& 7#64) ≠ 0#64 then 180 else
    if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else
      if remaining < len then 180 else 134) = _
  rw [if_neg nonnull]
  split
  · rfl
  rename_i mask
  split
  · rfl
  rename_i room
  split
  · rfl
  rename_i nz
  split
  · rfl
  rename_i length
  split
  · rfl
  rename_i budget
  exact (bad ⟨(headerChecks extent).mpr ⟨nonnull, Classical.not_not.mp mask, BitVec.not_lt.mp room⟩,
    (chunkChecks extent (BitVec.not_lt.mp room) next.toNat).mpr
      ⟨nz, BitVec.not_lt.mp length, BitVec.not_lt.mp budget⟩⟩).elim

theorem runTraversal {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    (fit : destinationFits (key l s).values) :
    ∀ nleft written (m : RAMMachine) (bound remaining link dst skip count : Word),
      remaining.toNat = nleft → Cursor l s m bound remaining link dst skip count →
      dst = address (destination (key l s)).base written →
      written + count.toNat = (key l s).values.count →
      (count = 0 → skip = 0) →
      ∃ t, Executes l.actualEntry (loopTrace l s bound remaining link dst skip count) m t ∧
        LoopResult l s m t written (traverse (key l s).values.arenaExtent
          (metadata (read64 s) (key l s).arena) link.toNat remaining.toNat skip.toNat count.toNat) := by
  intro nleft
  induction nleft using Nat.strongRecOn with
  | ind nleft ih =>
    intro written m bound remaining link dst skip count remains cur output counter skipEmpty
    let k := key l s
    let b := l.actualEntry
    let md := metadata (read64 s) k.arena
    let len := read64 s (address k.arena (link.toNat + 8))
    let next := read64 s (address k.arena link.toNat)
    let copies := min count.toNat (len.toNat-skip.toNat)
    let work := traverse k.values.arenaExtent md link.toNat remaining.toNat skip.toNat count.toNat
    change ∃ t, Executes b (loopTrace l s bound remaining link dst skip count) m t ∧
      LoopResult l s m t written work
    have exitNow (i : Nat) (v : Bool) (which : i = 180 ∨ i = 188)
        {head : RAMMachine} {preTrace : List Access}
        (pref : Executes b preTrace m head) (stable : Stable s head) (mem : head.mem = m.mem)
        (pc : At b head i) (status : (if i = 180 then 2#64 else if i = 184 then 1#64 else 0#64) =
          (if v then 0#64 else 2#64)) :
        ∃ t, Executes b (preTrace ++ retTrace b i) m t ∧ LoopResult l s m t written ⟨v, []⟩ := by
      obtain ⟨t, ret, info, finalMem, finalPC, result⟩ := statusRet h stable i pc
        (which.elim Or.inl (fun eq => Or.inr (Or.inr eq)))
      refine ⟨t, append pref ret, info, finalPC, result.trans status, ?_, ?_⟩
      · intro _ impossible
        simp at impossible
      · intro a _
        unfold liveByte
        rw [finalMem, mem]
    by_cases null : link = 0
    · have nullNat := (wordZero link).mp null
      obtain ⟨head, hw, hr⟩ := headerWalk h cur
      have headPC : At b head 178 := by simpa only [headerExit, if_pos null] using hr.pc
      let i := if remaining = 0 then 188 else 180
      let mid := jump b head i
      have term := site178 h hr.info.framed headPC (hr.remainingNull null)
      have cond : branchCond remaining 0 .BEQ = decide (remaining = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp [branchCond]
      simp only [cond, decide_eq_true_eq] at term
      have valid : (if i = 180 then 2#64 else if i = 184 then 1#64 else 0#64) =
          (if remaining.toNat == 0 then 0#64 else 2#64) := by
        by_cases e : remaining = 0
        · have iEq : i = 188 := if_pos e
          rw [iEq, (wordZero remaining).mp e]
          rfl
        · have iEq : i = 180 := if_neg e
          have ne : remaining.toNat ≠ 0 := fun t => e ((wordZero remaining).mpr t)
          have beq : (remaining.toNat == 0) = false := by simp [ne]
          rw [iEq, beq]
          rfl
      have which : i = 180 ∨ i = 188 := by unfold i; split <;> simp
      obtain ⟨t, walk, result⟩ := exitNow i (remaining.toNat == 0) which (append hw term)
        (hr.info.jump _ _) (show mid.mem = m.mem from hr.mem) (jumpPC _ _ _) valid
      have workEq : work = ⟨remaining.toNat == 0, []⟩ := by
        unfold work
        rw [traverse, if_pos nullNat]
      refine ⟨t, ?_, workEq ▸ result⟩
      rw [loopTrace, if_pos null]
      simpa only [i, List.append_assoc] using walk
    have nonnull := fun eq => null ((wordZero link).mpr eq)
    by_cases good : headerFits k.values.arenaExtent link.toNat ∧
        chunkFits k.values.arenaExtent link.toNat remaining.toNat (md link.toNat)
    · obtain ⟨headerFits, chunksFit⟩ := good
      have lenLE : len.toNat ≤ remaining.toNat := chunksFit.2.1
      have lenPos : 0 < len.toNat := chunksFit.1
      have nextRemaining : (remaining-len).toNat = remaining.toNat-len.toNat := natSub _ _ lenLE
      have smaller : (remaining-len).toNat < nleft := by omega
      have nbound : copies ≤ count.toNat := Nat.min_le_left _ _
      have width : copies < 2^64 := Nat.lt_of_le_of_lt nbound count.isLt
      have copyNat : (BitVec.ofNat 64 copies).toNat = copies := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      have nextCount : (count-BitVec.ofNat 64 copies).toNat = count.toNat-copies := by
        rw [natSub, copyNat]
        rwa [copyNat]
      have nextSkip : (BitVec.ofNat 64 (skip.toNat-len.toNat)).toNat = skip.toNat-len.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) skip.isLt)]
      have nextOutput : address dst copies = address (destination k).base (written + copies) := by
        rw [output, address_add]
      have counter' : written + copies + (count-BitVec.ofNat 64 copies).toNat = k.values.count := by
        change _ = k.values.count at counter
        omega
      have skipEmpty' : count-BitVec.ofNat 64 copies = 0 → BitVec.ofNat 64 (skip.toNat-len.toNat) = 0 := by
        intro empty
        have noCount := (wordZero _).mp empty
        rw [nextCount] at noCount
        apply (wordZero _).mpr
        rw [nextSkip]
        by_cases before : count = 0
        · have sk := (wordZero _).mp (skipEmpty before)
          omega
        · have positive := Nat.pos_of_ne_zero (fun eq => before ((wordZero _).mpr eq))
          have some := Nat.min_le_right count.toNat (len.toNat-skip.toNat)
          change copies ≤ len.toNat - skip.toNat at some
          omega
      obtain ⟨after, step, cursor, bytes, untouched⟩ :=
        validChunk h cur fit output counter skipEmpty headerFits chunksFit
      change ∀ a, (∀ i < copies, a ≠ address dst i) → liveByte s after a = liveByte s m a at untouched
      obtain ⟨t, walk, result⟩ := ih _ smaller (written + copies) after bound (remaining-len)
        next (address dst copies) (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 copies)
        rfl cursor nextOutput counter' skipEmpty'
      let rest := traverse k.values.arenaExtent md next.toNat (remaining.toNat-len.toNat)
        (skip.toNat-len.toNat) (count.toNat-copies)
      let front := List.range' (link.toNat + 16 + skip.toNat) copies
      have workEq : work = ⟨rest.valid, front ++ rest.sourceOffsets⟩ := by
        unfold work
        rw [traverse, if_neg nonnull, if_pos headerFits, dif_pos chunksFit]
        rfl
      have tailResult : LoopResult l s after t (written + copies) rest := by
        change LoopResult l s after t (written + copies) (traverse k.values.arenaExtent md next.toNat
          (remaining.toNat-len.toNat) (skip.toNat-len.toNat) (count.toNat-copies))
        rw [← nextRemaining, ← nextCount, ← nextSkip]
        exact result
      have traceEq : loopTrace l s bound remaining link dst skip count =
          (headerTrace l s bound remaining link ++ checkedTrace b (k.arena+link) dst skip count len copies) ++
            loopTrace l s bound (remaining-len) next (address dst copies)
              (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 copies) := by
        rw [loopTrace, if_neg null, if_pos headerFits, dif_pos chunksFit, List.append_assoc]
      refine ⟨t, traceEq ▸ append step walk, ?_⟩
      rw [workEq]
      have frontLen : front.length = copies := by simp [front]
      have tailLen := traversal_write_bound k.values.arenaExtent md next.toNat (remaining.toNat-len.toNat)
        (skip.toNat-len.toNat) (count.toNat-copies)
      change rest.sourceOffsets.length ≤ count.toNat-copies at tailLen
      refine ⟨result.info, result.pc, tailResult.status, ?_, ?_⟩
      · intro i hi
        change i < (front ++ rest.sourceOffsets).length at hi
        change liveByte s t (address (destination k).base (written + i)) =
          liveByte s s.machine (address k.arena (front ++ rest.sourceOffsets)[i])
        have index : i < copies + rest.sourceOffsets.length := by
          simpa only [List.length_append, frontLen] using hi
        by_cases copied : i < copies
        · rw [tailResult.untouched _ (fun j hj => ?_)]
          · rw [List.getElem_append_left (by rwa [frontLen])]
            have value := bytes i copied
            rw [output, address_add] at value
            simpa [front] using value
          · intro eq
            change written + count.toNat = k.values.count at counter
            have eqIndex := destinationDistinct h.geometry fit (show written + i < k.values.count by omega)
              (show written + copies + j < k.values.count by omega) eq
            omega
        · rw [List.getElem_append_right (by rw [frontLen]; omega)]
          simp only [frontLen]
          have tailIndex : i - copies < rest.sourceOffsets.length := by omega
          have value := tailResult.bytes (i-copies) tailIndex
          rwa [show written + copies + (i-copies) = written + i by omega] at value
      · intro a notWritten
        change ∀ i < (front ++ rest.sourceOffsets).length, _ at notWritten
        rw [List.length_append, frontLen] at notWritten
        rw [tailResult.untouched _ (fun j hj => ?_), untouched _ (fun i hi => ?_)]
        · rw [output, address_add]
          exact notWritten i (by omega)
        · rw [Nat.add_assoc]
          exact notWritten (copies + j) (by omega)
    · obtain ⟨head, hw, hr⟩ := headerWalk h cur
      have pc : At b head 180 := by
        simpa only [headerRejected cur.extent null good] using hr.pc
      obtain ⟨t, walk, result⟩ := exitNow 180 false (Or.inl rfl) hw hr.info hr.mem pc rfl
      have workEq : work = ⟨false, []⟩ := by
        unfold work
        rw [traverse, if_neg nonnull]
        by_cases ok : headerFits k.values.arenaExtent link.toNat
        · rw [if_pos ok, dif_neg (fun w => good ⟨ok,w⟩)]
        · rw [if_neg ok]
      refine ⟨t, ?_, workEq ▸ result⟩
      rw [loopTrace, if_neg null]
      by_cases ok : headerFits k.values.arenaExtent link.toNat
      · rw [if_pos ok, dif_neg (fun w => good ⟨ok,w⟩)]
        exact walk
      · rwa [if_neg ok]

end Quic.StreamRead.RISCV64
