import Proofs.QuicStreamReadX86TraceSpec
import Proofs.QuicStreamReadTraversal

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def ArenaStable (k : Public) (original current : Mem) : Prop :=
  ∀ i < k.values.arenaExtent, current.read (address k.arena i) = original.read (address k.arena i)

structure CursorRun (k : Public) (stop : Address) (written : Nat)
    (initial final : State) (original : Mem) (abstract : Traversal) : Prop where
  pc : final.cpu.rip = stop
  live : final.cpu.ms = none
  frame : frame initial final
  stack : final.cpu.regs.rsp = address initial.cpu.regs.rsp 8
  status : final.cpu.regs.rax = if abstract.valid then 0#64 else 2#64
  copied : ∀ i (hi : i < abstract.sourceOffsets.length),
    final.cpu.mem.read (address (destination k).base (written + i)) =
      original.read (address k.arena abstract.sourceOffsets[i])
  untouched : ∀ a, (∀ i < abstract.sourceOffsets.length,
    a ≠ address (destination k).base (written + i)) → final.cpu.mem.read a = initial.cpu.mem.read a

theorem wordStable {a : Address} {s t : Mem}
    (same : ∀ i < 8, s.read (address a i) = t.read (address a i)) :
    s.readSize .q a = t.readSize .q a := by
  unfold Mem.readSize
  apply Mem.readN_congr
  exact same

theorem chunkMetadata {k : Public} {written : Nat} {s : State}
    {original : Mem} (cur : Cursor k.entry k written s)
    (same : ArenaStable k original s.cpu.mem) (header : HeaderChecks s.cpu) :
    metadata (original.readSize .q) k.arena s.cpu.regs.r11.toNat =
      ⟨(nextChunk s.cpu).toNat, (chunkLength s.cpu).toNat⟩ := by
  have good := (cursorHeaderFits cur).mpr header
  have addr := chunkAddressEq cur
  have len : chunkAddress s.cpu + 8 = address k.arena (s.cpu.regs.r11.toNat + 8) := by
    rw [addr, ← address_add]
    rfl
  have capacity : s.cpu.regs.r11.toNat + 16 ≤ k.values.arenaExtent := good.2.2
  have word (off : Nat) (inside : off + 8 ≤ k.values.arenaExtent) :
      s.cpu.mem.readSize .q (address k.arena off) = original.readSize .q (address k.arena off) :=
    wordStable fun i hi => by rw [address_add]; exact same _ (by omega)
  unfold metadata nextChunk chunkLength
  rw [len, addr, word _ (by omega), word _ (by omega)]

theorem stepArena {os : OS} {stop : Address} {k : Public} {written : Nat} {s t : State}
    {copies : Nat} (g : Geometry os.profile k) (fits : destinationFits k.values)
    (step : CursorStep k.entry stop k written s t copies) : ArenaStable k s.cpu.mem t.cpu.mem := by
  intro i hi
  apply step.untouched
  intro j hj eq
  have loan : arenaRegion k ∈ readLoans os.profile k := by simp [readLoans, dataLoans]
  have count := step.cursor.count
  have dst := destination_address g fits (show written + j < k.values.count by omega)
  have a := address_within (arenaRegion k) (g.validReads _ loan) i 1
    (by decide) (by change i + 1 ≤ k.values.arenaExtent; omega)
  exact g.separate _ loan _ (eq ▸ dst) (a.contains (by decide))

theorem stepStackSlot {os : OS} {stop : Address} {k : Public} {written : Nat} {s t : State}
    {copies : Nat} (g : Geometry os.profile k) (fits : destinationFits k.values)
    (step : CursorStep k.entry stop k written s t copies) (stack : s.cpu.regs.rsp = k.sp) :
    t.cpu.mem.readSize .q t.cpu.regs.rsp = s.cpu.mem.readSize .q s.cpu.regs.rsp := by
  rw [step.stack, stack]
  apply wordStable
  intro i hi
  apply step.untouched
  intro j hj eq
  have loan : stackRegion os.profile k ∈ readLoans os.profile k := by simp [readLoans, dataLoans]
  have count := step.cursor.count
  have dst := destination_address g fits (show written + j < k.values.count by omega)
  have a := address_within (stackRegion os.profile k) (g.validReads _ loan) i 1
    (by decide) (by have size : (stackRegion os.profile k).size = 8 := by cases os <;> rfl
                    rw [size]; omega)
  exact g.separate _ loan _ (eq ▸ dst) (a.contains (by decide))

theorem returnCursor {k : Public} {stop : Address} {written : Nat} {s : State}
    {original : Mem} (ready : Ready k.entry stop s) (valid : Bool)
    (pc : s.cpu.rip = site k.entry (if valid then 69 else 65))
    (stack : s.cpu.regs.rsp = k.sp)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    ∃ t, Walk k.entry stop (if valid then okEvents k else invalidEvents k) s t ∧
      CursorRun k stop written s t original ⟨valid, []⟩ := by
  cases valid
  · have w := invalidReturn ready pc slot safe
    refine ⟨{s with cpu := popped stop (put k.entry 66 s.cpu .rax 2)}, by simpa [invalidEvents, stack] using w, rfl, ready.live, ⟨rfl,rfl,rfl⟩,
      rfl, rfl, ?_, fun _ _ => rfl⟩
    intro i hi
    simp at hi
  · have w := okReturn ready pc slot safe
    refine ⟨{s with cpu := popped stop (xorZero k.entry 70 s.cpu .rax)}, by simpa [okEvents, stack] using w, rfl, ready.live, ⟨rfl,rfl,rfl⟩,
      rfl, rfl, ?_, fun _ _ => rfl⟩
    intro i hi
    simp at hi

theorem prefixCursor {k : Public} {stop : Address} {written : Nat} {s t u : State}
    {original : Mem} {abstract : Traversal} (mem : t.cpu.mem = s.cpu.mem)
    (sp : t.cpu.regs.rsp = s.cpu.regs.rsp) (fr : frame s t)
    (tail : CursorRun k stop written t u original abstract) :
    CursorRun k stop written s u original abstract := by
  refine ⟨tail.pc, tail.live, frameTrans fr tail.frame, ?_, tail.status, tail.copied, ?_⟩
  · rw [tail.stack, sp]
  · intro a away
    rw [tail.untouched _ away, mem]

theorem mergeCursor {os : OS} {stop : Address} {k : Public} {written : Nat}
    {s t u : State} {copies : Nat} {original : Mem} {rest : Traversal}
    (g : Geometry os.profile k) (fits : destinationFits k.values)
    (same : ArenaStable k original s.cpu.mem)
    (step : CursorStep k.entry stop k written s t copies)
    (tail : CursorRun k stop (written + copies) t u original rest)
    (sources : s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat + copies ≤ k.values.arenaExtent ∨ copies = 0)
    (length : rest.sourceOffsets.length ≤ t.cpu.regs.r9.toNat) :
    let front := List.range' (s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat) copies
    CursorRun k stop written s u original ⟨rest.valid, front ++ rest.sourceOffsets⟩ := by
  let front := List.range' (s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat) copies
  have frontLen : front.length = copies := by simp [front]
  have total := step.cursor.count
  refine ⟨tail.pc, tail.live, frameTrans step.frame tail.frame, ?_, tail.status, ?_, ?_⟩
  · rw [tail.stack, step.stack]
  · intro i hi
    change i < (front ++ rest.sourceOffsets).length at hi
    change u.cpu.mem.read (address (destination k).base (written + i)) =
      original.read (address k.arena (front ++ rest.sourceOffsets)[i])
    have index : i < copies + rest.sourceOffsets.length := by simpa only [List.length_append, frontLen] using hi
    by_cases copied : i < copies
    · rw [tail.untouched _ (fun j hj => ?_), step.bytes i copied]
      · rw [List.getElem_append_left (by rwa [frontLen])]
        have within : s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat + i < k.values.arenaExtent := by omega
        simpa [front] using same _ within
      · intro eq
        have eqIndex := destinationDistinct g fits (show written + i < k.values.count by omega)
          (show written + copies + j < k.values.count by omega) eq
        omega
    · rw [List.getElem_append_right (by rw [frontLen]; omega)]
      simp only [frontLen]
      have tailIndex : i - copies < rest.sourceOffsets.length := by omega
      have value := tail.copied (i-copies) tailIndex
      rwa [show written + copies + (i-copies) = written + i by omega] at value
  · intro a untouched
    change ∀ i < (front ++ rest.sourceOffsets).length, _ at untouched
    rw [List.length_append, frontLen] at untouched
    rw [tail.untouched _ (fun j hj => ?_), step.untouched _ (fun i hi => untouched i (by omega))]
    rw [Nat.add_assoc]
    exact untouched (copies + j) (by omega)


theorem runTraversal {os : OS} {stop : Address} {k : Public} {original : Mem}
    (g : Geometry os.profile k) (fits : destinationFits k.values) (safe : canonical stop = true) :
    ∀ remaining written (s : State), s.cpu.regs.rdi.toNat = remaining →
      Cursor k.entry k written s → Ready k.entry stop s →
      s.cpu.regs.rsp = k.sp → s.cpu.mem.readSize .q s.cpu.regs.rsp = stop →
      ArenaStable k original s.cpu.mem → (s.cpu.regs.r9 = 0#64 → s.cpu.regs.r10 = 0#64) →
      let md := metadata (original.readSize .q) k.arena
      let work := traverse k.values.arenaExtent md s.cpu.regs.r11.toNat remaining
        s.cpu.regs.r10.toNat s.cpu.regs.r9.toNat
      ∃ t, Walk k.entry stop (loopEvents k md s.cpu.regs.r11.toNat remaining s.cpu.regs.r10.toNat
        s.cpu.regs.r9.toNat written) s t ∧ CursorRun k stop written s t original work := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro written s remains cur ready sp slot same skipEmpty
    let md := metadata (original.readSize .q) k.arena
    let work := traverse k.values.arenaExtent md s.cpu.regs.r11.toNat remaining
      s.cpu.regs.r10.toNat s.cpu.regs.r9.toNat
    let trace := loopEvents k md s.cpu.regs.r11.toNat remaining s.cpu.regs.r10.toNat s.cpu.regs.r9.toNat written
    change ∃ t, Walk k.entry stop trace s t ∧ CursorRun k stop written s t original work
    let mid := {s with cpu := afterHeader k.entry s.cpu}
    have head : Walk k.entry stop (headerTrace k.entry s.cpu) s mid := headerWalk ready cur.pc
    obtain ⟨midFrame, midMem, midLive, midSP, _, _, _, _, _⟩ := headerStable k.entry s
    have midReady : Ready k.entry stop mid := ready.replaceCpu _ midMem (midLive.trans ready.live)
    have midStack : mid.cpu.regs.rsp = k.sp := midSP.trans sp
    have midSlot : mid.cpu.mem.readSize .q mid.cpu.regs.rsp = stop := by rw [midMem, midSP, slot]
    have headTrace : headerTrace k.entry s.cpu =
        headerEvents k s.cpu.regs.r11.toNat remaining (chunkLength s.cpu).toNat := by
      rw [← remains]
      exact headerEventsMatch cur
    by_cases nil : s.cpu.regs.r11 = 0#64
    · have null : s.cpu.regs.r11.toNat = 0 := congrArg BitVec.toNat nil
      have terminal := nullTerminalWalk midReady (headerNullPC k.entry s.cpu nil)
      have budget : mid.cpu.regs.rdi = s.cpu.regs.rdi := by
        change (afterHeader k.entry s.cpu).regs.rdi = _
        rw [afterHeader, if_pos nil]
        rfl
      have empty : mid.cpu.regs.rdi = 0 ↔ remaining = 0 := by
        rw [budget, ← remains]
        exact BitVec.toNat_inj.symm
      let valid := remaining == 0
      let exit := {mid with cpu := toSite k.entry (if mid.cpu.regs.rdi = 0 then 69 else 65) (terminalTest k.entry mid.cpu)}
      have exitReady : Ready k.entry stop exit := midReady.replaceCpu _ rfl midReady.live
      have exitPC : exit.cpu.rip = site k.entry (if valid then 69 else 65) := by
        change site k.entry (if mid.cpu.regs.rdi = 0 then 69 else 65) = _
        simp only [empty, valid, beq_iff_eq]
      obtain ⟨t, ret, result⟩ := returnCursor (written := written) (original := original)
        exitReady valid exitPC midStack midSlot safe
      have bad : ¬ headerFits k.values.arenaExtent s.cpu.regs.r11.toNat := by
        intro h
        have := h.1
        omega
      have workEq : work = ⟨valid, []⟩ := by
        unfold work
        rw [traverse, if_pos null]
      have traceEq : trace = headerTrace k.entry s.cpu ++ terminalEvents k remaining := by
        unfold trace
        rw [loopEvents, if_pos null, headTrace,
          headerEventsIrrelevant _ _ _ _ _ bad]
      refine ⟨t, ?_, ?_⟩
      · rw [traceEq]
        simpa only [terminalEvents, valid, beq_iff_eq] using head.append (terminal.append ret)
      · rw [workEq]
        exact prefixCursor midMem midSP midFrame
          (prefixCursor (s := mid) (t := exit) rfl rfl ⟨rfl,rfl,rfl⟩ result)
    have badEnd (invalid : ¬ (HeaderChecks s.cpu ∧ ChunkChecks s.cpu))
        (workEq : work = ⟨false, []⟩)
        (traceEq : trace = headerTrace k.entry s.cpu ++ invalidEvents k) :
        ∃ t, Walk k.entry stop trace s t ∧ CursorRun k stop written s t original work := by
      obtain ⟨t, ret, result⟩ := returnCursor (written := written) (original := original)
        midReady false (headerReject k.entry s.cpu nil invalid) midStack midSlot safe
      exact ⟨t, traceEq ▸ head.append ret, workEq ▸ prefixCursor midMem midSP midFrame result⟩
    have nonnull : s.cpu.regs.r11.toNat ≠ 0 := fun yes => nil (BitVec.eq_of_toNat_eq yes)
    by_cases bounded : HeaderChecks s.cpu
    · have header := (cursorHeaderFits cur).mpr bounded
      have mdEq : md s.cpu.regs.r11.toNat = ⟨(nextChunk s.cpu).toNat, (chunkLength s.cpu).toNat⟩ :=
        chunkMetadata cur same bounded
      have chunkIff : chunkFits k.values.arenaExtent s.cpu.regs.r11.toNat remaining (md s.cpu.regs.r11.toNat)
          ↔ ChunkChecks s.cpu := by
        rw [mdEq, ← remains]
        exact cursorChunkFits cur bounded _
      by_cases chunk : ChunkChecks s.cpu
      · let copies := min s.cpu.regs.r9.toNat ((chunkLength s.cpu).toNat - s.cpu.regs.r10.toNat)
        let front := List.range' (s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat) copies
        let rest := traverse k.values.arenaExtent md (nextChunk s.cpu).toNat
          (remaining - (chunkLength s.cpu).toNat) (s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat)
          (s.cpu.regs.r9.toNat - copies)
        have good := chunkIff.mpr chunk
        rw [mdEq] at good
        have expand : work = ⟨rest.valid, front ++ rest.sourceOffsets⟩ := by
          unfold work
          rw [traverse, if_neg nonnull, if_pos header, mdEq, dif_pos good]
          rfl
        obtain ⟨t, step, facts⟩ := validChunk g fits ready cur bounded chunk skipEmpty
        have smaller : remaining - (chunkLength s.cpu).toNat < remaining := by
          have positive : 0 < (chunkLength s.cpu).toNat :=
            Nat.pos_of_ne_zero fun zero => chunk.1 (BitVec.eq_of_toNat_eq zero)
          have amount : (chunkLength s.cpu).toNat ≤ s.cpu.regs.rdi.toNat := chunk.2.2
          omega
        have nextRem : t.cpu.regs.rdi.toNat = remaining - (chunkLength s.cpu).toNat :=
          facts.remaining.trans (congrArg (· - (chunkLength s.cpu).toNat) remains)
        have nextCount : t.cpu.regs.r9.toNat = s.cpu.regs.r9.toNat - copies := by
          have before := cur.count
          have after := facts.cursor.count
          change written + copies + t.cpu.regs.r9.toNat = k.values.count at after
          omega
        have skips : t.cpu.regs.r9 = 0#64 → t.cpu.regs.r10 = 0#64 := by
          intro zero
          apply BitVec.eq_of_toNat_eq
          have noCount : t.cpu.regs.r9.toNat = 0 := congrArg BitVec.toNat zero
          rw [facts.skip]
          change s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat = 0
          by_cases old : s.cpu.regs.r9 = 0#64
          · rw [skipEmpty old]
            exact Nat.zero_sub _
          · have positive : s.cpu.regs.r9.toNat ≠ 0 := fun e => old (BitVec.eq_of_toNat_eq e)
            unfold copies at nextCount
            omega
        obtain ⟨u, tail, result⟩ := ih _ smaller _ t nextRem facts.cursor facts.ready
          (facts.stack.trans sp) ((stepStackSlot g fits facts sp).trans slot)
          (fun i h => (stepArena g fits facts i h).trans (same i h)) skips
        have sameWork : traverse k.values.arenaExtent md t.cpu.regs.r11.toNat
            (remaining - (chunkLength s.cpu).toNat) t.cpu.regs.r10.toNat t.cpu.regs.r9.toNat = rest := by
          rw [facts.link, facts.skip, nextCount]
        change CursorRun k stop (written + copies) t u original _ at result
        rw [sameWork] at result
        have sources : s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat + copies ≤ k.values.arenaExtent ∨
            copies = 0 := by
          have physical := ((cursorChunkFits cur bounded 0).mpr chunk).2.2
          change s.cpu.regs.r11.toNat + 16 + (chunkLength s.cpu).toNat ≤ k.values.arenaExtent at physical
          unfold copies
          omega
        have bound : rest.sourceOffsets.length ≤ t.cpu.regs.r9.toNat := by
          rw [nextCount]
          exact traversal_write_bound _ _ _ _ _ _
        refine ⟨u, ?_, expand ▸ mergeCursor g fits same facts result sources bound⟩
        change Walk k.entry stop (loopEvents k md t.cpu.regs.r11.toNat _ t.cpu.regs.r10.toNat t.cpu.regs.r9.toNat _) t u at tail
        rw [facts.link, facts.skip, nextCount] at tail
        unfold trace
        rw [loopEvents, if_neg nonnull, if_pos header, mdEq, dif_pos good]
        simpa only [List.append_assoc, headTrace] using step.append tail
      · apply badEnd (fun h => chunk h.2)
        · unfold work
          rw [traverse]
          simp only [nonnull, if_false, if_pos header, dif_neg (fun h => chunk (chunkIff.mp h))]
        · unfold trace
          rw [loopEvents, if_neg nonnull, if_pos header, headTrace, mdEq]
          have bad := fun h => chunk (chunkIff.mp h)
          rw [mdEq] at bad
          rw [dif_neg bad]
    · have bad : ¬ headerFits k.values.arenaExtent s.cpu.regs.r11.toNat :=
        fun h => bounded ((cursorHeaderFits cur).mp h)
      apply badEnd (fun h => bounded h.1)
      · unfold work
        rw [traverse]
        simp only [nonnull, if_false, if_neg bad]
      · unfold trace
        rw [loopEvents, if_neg nonnull, if_neg bad, headTrace, headerEventsIrrelevant _ _ _ _ _ bad]

end Quic.StreamRead.X86_64
