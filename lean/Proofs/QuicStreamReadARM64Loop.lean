import Proofs.QuicStreamReadARM64LoopStep
import Proofs.QuicStreamReadTraversal

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

def ArenaStable (k : Public) (original current : Memory) : Prop :=
  ∀ i < k.values.arenaExtent, current.read8 (address k.arena i) = original.read8 (address k.arena i)

structure CursorRun (k : Public) (resume : Address) (written : Nat)
    (initial final : CPU) (original : Memory) (abstract : Traversal) : Prop where
  pc : final.pc = resume
  live : final.status = .Running
  core : CoreFrame initial final
  perms : final.mem.perm = initial.mem.perm
  readable : ∀ a w, initial.mem.canRead a w = true → final.mem.canRead a w = true
  status : reg final 0 = if abstract.valid then 0#64 else 2#64
  copied : ∀ i (hi : i < abstract.sourceOffsets.length),
    final.mem.read8 (address (destination k).base (written + i)) =
      original.read8 (address k.arena abstract.sourceOffsets[i])
  untouched : ∀ a, (∀ i < abstract.sourceOffsets.length,
    a ≠ address (destination k).base (written + i)) → final.mem.read8 a = initial.mem.read8 a

theorem chunkMetadata {base : Address} {k : Public} {written : Nat} {s : CPU}
    {original : Memory} (cursor : Cursor base k written s)
    (same : ArenaStable k original s.mem) (header : HeaderChecks s) :
    metadata original.read64 k.arena (reg s 7).toNat =
      ⟨(chunkNext s).toNat, (chunkLength s).toNat⟩ := by
  have good := (cursorHeaderFits cursor).mpr header
  have next : chunkAddress s = address k.arena (reg s 7).toNat := by
    unfold chunkAddress address
    rw [cursor.arena, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have len : chunkAddress s + 8 = address k.arena ((reg s 7).toNat + 8) := by
    rw [next, ← address_add]
    rfl
  have capacity : (reg s 7).toNat + 16 ≤ k.values.arenaExtent := good.2.2
  have word (off : Nat) (inside : off + 8 ≤ k.values.arenaExtent) :
      s.mem.read64 (address k.arena off) = original.read64 (address k.arena off) := by
    apply readWordStable
    intro i hi
    rw [address_add]
    exact same _ (by omega)
  unfold metadata chunkLength chunkNext
  rw [len, next, word _ (by omega), word _ (by omega)]

theorem stepArena {os : OS} {base resume : Address} {k : Public} {written : Nat} {s t : CPU}
    {copies : Nat} (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (step : CursorStep os base resume k written s t copies) : ArenaStable k s.mem t.mem := by
  intro i hi
  apply step.unchanged
  intro j hj eq
  have arena : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have count := step.cursor.count
  have dst := destination_address geometry fits (show written + j < k.values.count by omega)
  exact geometry.separate _ (List.mem_cons_of_mem _ arena) _ (eq ▸ dst)
    ((arenaByte geometry hi).contains (by decide))

theorem terminalCursor {base resume : Address} {k : Public} {written : Nat} {s t : CPU}
    {original : Memory} {valid : Bool}
    (readonly : ReadOnly s t) (ready : Ready base resume s)
    (pc : t.pc = resume) (status : reg t 0 = if valid then 0#64 else 2#64) :
    CursorRun k resume written s t original ⟨valid, []⟩ := by
  refine ⟨pc, (readonly.ready ready).live, readonly.core, congrArg (·.perm) readonly.memory,
    (by rw [readonly.memory]; exact fun _ _ r => r), status, ?_, fun a _ => by rw [readonly.memory]⟩
  intro i hi
  simp at hi

theorem mergeCursor {os : OS} {base resume : Address} {k : Public} {written : Nat}
    {s t u : CPU} {copies : Nat} {original : Memory} {rest : Traversal}
    (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (same : ArenaStable k original s.mem)
    (step : CursorStep os base resume k written s t copies)
    (tail : CursorRun k resume (written + copies) t u original rest)
    (sources : (reg s 7).toNat + 16 + (reg s 5).toNat + copies ≤ k.values.arenaExtent ∨ copies = 0)
    (length : rest.sourceOffsets.length ≤ (reg t 6).toNat) :
    let front := List.range' ((reg s 7).toNat + 16 + (reg s 5).toNat) copies
    CursorRun k resume written s u original ⟨rest.valid, front ++ rest.sourceOffsets⟩ := by
  let front := List.range' ((reg s 7).toNat + 16 + (reg s 5).toNat) copies
  have frontLen : front.length = copies := by simp [front]
  have total := step.cursor.count
  refine ⟨tail.pc, tail.live, step.frame.trans tail.core, tail.perms.trans step.perm,
    fun a w r => tail.readable a w (step.readable a w r), tail.status, ?_, ?_⟩
  · intro i hi
    change i < (front ++ rest.sourceOffsets).length at hi
    change u.mem.read8 (address (destination k).base (written + i)) =
      original.read8 (address k.arena (front ++ rest.sourceOffsets)[i])
    have index : i < copies + rest.sourceOffsets.length := by
      simpa only [List.length_append, frontLen] using hi
    by_cases copied : i < copies
    · rw [tail.untouched _ (fun j hj => ?_), step.copied i copied]
      · rw [List.getElem_append_left (by rwa [frontLen])]
        have within : (reg s 7).toNat + 16 + (reg s 5).toNat + i < k.values.arenaExtent := by omega
        simpa [front] using same _ within
      · intro eq
        have eqIndex := destinationIndexDistinct geometry fits (written + i) (written + copies + j)
          (by omega) (by omega) eq
        omega
    · rw [List.getElem_append_right (by rw [frontLen]; omega)]
      simp only [frontLen]
      have tailIndex : i - copies < rest.sourceOffsets.length := by omega
      have value := tail.copied (i-copies) tailIndex
      rwa [show written + copies + (i-copies) = written + i by omega] at value
  · intro a unchanged
    change ∀ i < (front ++ rest.sourceOffsets).length, _ at unchanged
    rw [List.length_append, frontLen] at unchanged
    rw [tail.untouched _ (fun j hj => ?_), step.unchanged _ (fun i hi => unchanged i (by omega))]
    rw [Nat.add_assoc]
    exact unchanged (copies + j) (by omega)

theorem runTraversal {os : OS} {base resume : Address} {k : Public} {original : Memory}
    (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (baseEq : base = k.entry) :
    ∀ remaining written (s : CPU), (reg s 0).toNat = remaining →
      Cursor base k written s → LoopLoans os.profile k s →
      Ready base resume s → reg s 30 = resume → ArenaStable k original s.mem →
      (reg s 6 = 0#64 → reg s 5 = 0#64) →
      let work := traverse k.values.arenaExtent (metadata original.read64 k.arena)
        (reg s 7).toNat remaining (reg s 5).toNat (reg s 6).toNat
      ∃ es t, Walk base resume es s t ∧ CursorRun k resume written s t original work ∧
        Events os k es ∧ es.length ≤ 16 + 24 * remaining + 8 * (reg s 6).toNat ∧
        es = loopEventsOf k (metadata original.read64 k.arena) (reg s 7).toNat remaining
          (reg s 5).toNat (reg s 6).toNat written := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro written s remains cursor loans ready ret same skipEmpty
    let md := metadata original.read64 k.arena
    let work := traverse k.values.arenaExtent md (reg s 7).toNat remaining (reg s 5).toNat (reg s 6).toNat
    change ∃ es t, Walk base resume es s t ∧ CursorRun k resume written s t original work ∧
      Events os k es ∧ es.length ≤ 16 + 24 * remaining + 8 * (reg s 6).toNat ∧
      es = loopEventsOf k md (reg s 7).toNat remaining (reg s 5).toNat (reg s 6).toNat written
    let mid := (headerTest base s).cpu
    have head := cursorHeaderWalk geometry cursor loans ready
    have readonly : ReadOnly s mid := headerReadOnly _ _
    obtain ⟨headEvents, headBound⟩ := headerEvents geometry (baseEq ▸ cursor)
    replace headEvents : Events os k (headerTest base s).events := by rwa [baseEq]
    replace headBound : (headerTest base s).events.length ≤ 13 := by rwa [baseEq]
    have headTrace : (headerTest base s).events =
        headerEventsOf k (reg s 7).toNat remaining (chunkLength s).toNat := by
      rw [baseEq, ← remains]
      exact headerEventsMatch (baseEq ▸ cursor)
    by_cases nil : reg s 7 = 0#64
    · have midCPU : mid = advanceTo base 59 s := headerTerminal _ _ nil
      have tail := terminalWalk (readonly.ready ready) (show mid.pc = site base 59 from
        midCPU ▸ rfl) (readonly.core.link.trans ret)
      let exit := if reg mid 0 = 0#64 then 64 else 60
      let out := statusTail resume exit (advanceTo base exit mid)
      have readonlyTail := (readonly.trans (ReadOnly.advanceTo base exit mid)).trans
        (statusTailReadOnly resume exit (advanceTo base exit mid))
      have eqn : work = ⟨remaining == 0, []⟩ := by
        unfold work
        rw [traverse]
        exact if_pos (congrArg BitVec.toNat nil)
      rw [eqn]
      have exitBound : exit ≤ 64 := by
        unfold exit
        split <;> decide
      have exits : Events os k [idle base 59, idle base exit, idle base (exit+1)] := by
        rw [baseEq]
        exact safeIdleTrace geometry (is := [59,exit,exit+1]) (by simp; omega)
      have time : ((headerTest base s).events ++ [idle base 59, idle base exit,
          idle base (exit+1)]).length ≤ 16 + 24 * remaining + 8 * (reg s 6).toNat := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine ⟨_, out, head.append tail, terminalCursor readonlyTail ready rfl ?_,
        headEvents.append exits, time, ?_⟩
      have budget : reg mid 0 = 0#64 ↔ remaining = 0 := by
        rw [midCPU, reg_advanceTo, ← remains]
        exact BitVec.toNat_inj.symm
      change reg (statusTail resume exit _) 0 = _
      rw [statusTailResult]
      by_cases zero : remaining = 0
      · have e : exit = 64 := if_pos (budget.mpr zero)
        simp [e, zero]
      · have e : exit = 60 := if_neg (fun yes => zero (budget.mp yes))
        simp [e, zero]
      · have none : (reg s 7).toNat = 0 := congrArg BitVec.toNat nil
        have bad : ¬ headerFits k.values.arenaExtent (reg s 7).toNat := by
          intro h
          have := h.1
          omega
        have budget : reg mid 0 = 0#64 ↔ remaining = 0 := by
          rw [midCPU, reg_advanceTo, ← remains]
          exact BitVec.toNat_inj.symm
        rw [loopEventsOf, if_pos none, headTrace,
          headerEventsIrrelevant _ _ _ _ (md (reg s 7).toNat).length bad]
        have tailEq : [idle base 59, idle base exit, idle base (exit+1)] =
            terminalEventsOf k.entry remaining := by
          unfold terminalEventsOf exit
          simp only [baseEq, budget]
        exact congrArg (fun es => _ ++ es) tailEq
    have badEnd (invalid : ¬ (HeaderChecks s ∧ ChunkChecks s)) (badWork : work = ⟨false, []⟩)
        (badTrace : (headerTest base s).events ++ [idle base 60, idle base 61] =
          loopEventsOf k md (reg s 7).toNat remaining (reg s 5).toNat (reg s 6).toNat written) :
        ∃ es t, Walk base resume es s t ∧ CursorRun k resume written s t original work ∧
        Events os k es ∧ es.length ≤ 16 + 24 * remaining + 8 * (reg s 6).toNat ∧
        es = loopEventsOf k (metadata original.read64 k.arena) (reg s 7).toNat remaining
          (reg s 5).toNat (reg s 6).toNat written := by
      let out := statusTail resume 60 mid
      have tail := returnAt (Or.inl rfl) (readonly.ready ready) (headerReject _ _ nil invalid)
        (readonly.core.link.trans ret)
      rw [badWork]
      have exits : Events os k [idle base 60, idle base 61] := by
        rw [baseEq]
        exact safeIdleTrace geometry (is := [60,61]) (by simp)
      refine ⟨_, out, head.append tail,
        terminalCursor (readonly.trans (statusTailReadOnly resume 60 mid)) ready rfl
          (statusTailResult _ _ _), headEvents.append exits, ?_, badTrace⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have nonnull : (reg s 7).toNat ≠ 0 := fun yes => nil (BitVec.eq_of_toNat_eq yes)
    by_cases bounded : HeaderChecks s
    · have header := (cursorHeaderFits cursor).mpr bounded
      have mdEq : md (reg s 7).toNat = ⟨(chunkNext s).toNat, (chunkLength s).toNat⟩ :=
        chunkMetadata cursor same bounded
      have chunkIff : chunkFits k.values.arenaExtent (reg s 7).toNat remaining (md (reg s 7).toNat)
          ↔ ChunkChecks s := by
        rw [mdEq, ← remains]
        exact cursorChunkFits cursor bounded _
      by_cases chunk : ChunkChecks s
      · let copies := min (reg s 6).toNat ((chunkLength s).toNat - (reg s 5).toNat)
        let front := List.range' ((reg s 7).toNat + 16 + (reg s 5).toNat) copies
        let rest := traverse k.values.arenaExtent md (chunkNext s).toNat
          (remaining - (chunkLength s).toNat) ((reg s 5).toNat - (chunkLength s).toNat)
          ((reg s 6).toNat - copies)
        have expand : work = ⟨rest.valid, front ++ rest.sourceOffsets⟩ := by
          unfold work
          rw [traverse]
          simp only [nonnull, if_false, if_pos header]
          have good := chunkIff.mpr chunk
          rw [mdEq] at good
          rw [mdEq, dif_pos good]
          rfl
        obtain ⟨es, t, step, facts, stepEvents, stepBound, stepTrace⟩ := validCursorStep geometry fits baseEq cursor loans ready bounded chunk skipEmpty
        have smaller : remaining - (chunkLength s).toNat < remaining := by
          have nonzero := chunk.1
          have positive : 0 < (chunkLength s).toNat := by
            apply Nat.pos_of_ne_zero
            exact fun zero => nonzero (BitVec.eq_of_toNat_eq zero)
          have amount : (chunkLength s).toNat ≤ (reg s 0).toNat := chunk.2.2
          omega
        have nextRem : (reg t 0).toNat = remaining - (chunkLength s).toNat := facts.remaining.trans
          (congrArg (· - (chunkLength s).toNat) remains)
        have nextCount : (reg t 6).toNat = (reg s 6).toNat - copies := by
          have total := cursor.count
          have after := facts.cursor.count
          unfold copies at *
          omega
        have skips : reg t 6 = 0#64 → reg t 5 = 0#64 := by
          intro zero
          apply BitVec.eq_of_toNat_eq
          have noCount : (reg t 6).toNat = 0 := congrArg BitVec.toNat zero
          rw [facts.skip]
          change (reg s 5).toNat - (chunkLength s).toNat = 0
          by_cases old : reg s 6 = 0#64
          · rw [skipEmpty old]
            exact Nat.zero_sub _
          · have positive : (reg s 6).toNat ≠ 0 := fun e => old (BitVec.eq_of_toNat_eq e)
            unfold copies at nextCount
            omega
        obtain ⟨fs, u, tail, result, tailEvents, tailBound, tailTrace⟩ := ih _ smaller _ t nextRem facts.cursor facts.loans facts.ready
          (facts.frame.link.trans ret) (fun i h => (stepArena geometry fits facts i h).trans (same i h)) skips
        have sameWork : traverse k.values.arenaExtent md (reg t 7).toNat
            (remaining - (chunkLength s).toNat) (reg t 5).toNat (reg t 6).toNat = rest := by
          rw [facts.link, facts.skip, nextCount]
        change CursorRun k resume (written + copies) t u original _ at result
        rw [sameWork] at result
        have sources : (reg s 7).toNat + 16 + (reg s 5).toNat + copies ≤ k.values.arenaExtent ∨
            copies = 0 := by
          have physical := ((cursorChunkFits cursor bounded 0).mpr chunk).2.2
          change (reg s 7).toNat + 16 + (chunkLength s).toNat ≤ k.values.arenaExtent at physical
          unfold copies
          omega
        have bound : rest.sourceOffsets.length ≤ (reg t 6).toNat := by
          rw [nextCount]
          exact traversal_write_bound _ _ _ _ _ _
        refine ⟨_, u, step.append tail, expand ▸ mergeCursor geometry fits same facts result sources bound,
          stepEvents.append tailEvents, ?_, ?_⟩
        · rw [List.length_append]
          rw [nextCount] at tailBound
          have room : copies ≤ (reg s 6).toNat := Nat.min_le_left _ _
          omega
        · conv => rhs; rw [loopEventsOf]
          rw [stepTrace, tailTrace, remains, facts.link, facts.skip, nextCount, if_neg nonnull, if_pos header]
          have good := chunkIff.mpr chunk
          rw [mdEq] at good
          rw [mdEq, dif_pos good]
          simp only [checkedEventsOf, List.append_assoc]
          rfl
      · apply badEnd (fun h => chunk h.2)
        · unfold work
          rw [traverse]
          simp only [nonnull, if_false, if_pos header, dif_neg (fun h => chunk (chunkIff.mp h))]
        · rw [loopEventsOf, if_neg nonnull, if_pos header, headTrace, baseEq, mdEq]
          have bad := fun h => chunk (chunkIff.mp h)
          rw [mdEq] at bad
          rw [dif_neg bad]
    · have badHeader : ¬ headerFits k.values.arenaExtent (reg s 7).toNat :=
        fun h => bounded ((cursorHeaderFits cursor).mp h)
      apply badEnd (fun h => bounded h.1)
      · unfold work
        rw [traverse]
        simp only [nonnull, if_false, if_neg badHeader]
      · rw [loopEventsOf, if_neg nonnull, if_neg badHeader, headTrace, baseEq,
          headerEventsIrrelevant _ _ _ _ (md (reg s 7).toNat).length badHeader]

end Quic.StreamRead.ARM64
