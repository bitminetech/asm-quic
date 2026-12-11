import Proofs.QuicStreamFindARM64Fetch
import Proofs.QuicStreamFindBounds

namespace Quic.StreamFind.ARM64

open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local irreducible] executeAt slot checkID

def LoopContext.address (ctx : LoopContext) (index : Word) : Word :=
  ctx.state + StreamAt.result ctx.table index

def LoopContext.readTable (ctx : LoopContext) : Table where
  id i := ctx.memory.read64 (ctx.address i + 32)
  next i := ctx.memory.read64 (ctx.address i + 24)

def findLoop (entry : Word) : Nat → State → Option State
  | 0, s =>
    let checked := executeAt entry 5 (executeAt entry 4 s)
    if checked.pc = entry + 52#64 then some checked else none
  | fuel + 1, s =>
    let checked := executeAt entry 5 (executeAt entry 4 s)
    if checked.pc = entry + 52#64 then some checked
    else
      let compared := checkID entry (slot entry checked)
      if compared.pc = entry + 52#64 then some compared
      else findLoop entry fuel (executeAt entry 12 (executeAt entry 11 compared))

def loopPCs (query : Word) : List Slot → List Nat
  | [] => [16,20]
  | slot :: tail =>
    [16,20,24,28,32,36,40] ++ if slot.id = query then [] else [44,48] ++ loopPCs query tail

def loopReads (ctx : LoopContext) (slots : List Slot) : List (Word × Nat) :=
  scanWords ctx.state ctx.table ctx.id slots

theorem loopPCs_reference (id : Word) (slots : List Slot) :
    loopPCs id slots = (visits id slots).flatMap (fun v => perSlotPCs .linuxArm v.hit) ++
      (if (first id slots).isNone then sentinelPCs .linuxArm else []) := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    by_cases hit : slot.id = id <;> simp [loopPCs, visits, first, hit, perSlotPCs] at * <;> assumption

theorem fetched_retirement_bound (entry : Word) (s t : State)
    (slots : List Slot) (readWords writtenWords : List (Word × Nat))
    (trace : Executed entry s ([0,4,8,12] ++
      loopPCs (s.mem.read64 (s.readReg64 (.gpr 2))) slots ++ [52,56,60]) t readWords writtenWords) :
    ∃ events, Quic.Rd8.ARM64.Fetched (program entry) s events t ∧
      events.length ≤ 9 * slots.length + 10 := by
  obtain ⟨events, run, PCs, _, _⟩ := trace
  refine ⟨events, run, ?_⟩
  have lengths := congrArg List.length PCs
  simp only [List.length_map] at lengths
  rw [lengths, loopPCs_reference, ← List.append_assoc]
  exact path_bound .linuxArm _ slots

theorem findLoop_correct (entry : Word) (count : Nat)
    (ctx : LoopContext) (slots : List Slot) (links : Links ctx.readTable count slots)
    (readable : ∀ i : Word, i.toNat < count →
      ctx.memory.canRead (ctx.address i + 32) 8 = true ∧
      ctx.memory.canRead (ctx.address i + 24) 8 = true)
    (fuel : Nat) (enough : slots.length ≤ fuel) (s : State)
    (context : loopContext s = ctx) (live : s.status = .Running)
    (pc : s.pc = entry + 16#64) (cursor : s.readReg64 (.gpr 5) = head slots)
    (stride : s.readReg64 (.gpr 6) = 352) :
    ∃ t, findLoop entry fuel s = some t ∧ t.pc = entry + 52#64 ∧
      t.status = .Running ∧ loopContext t = ctx ∧
      t.readReg64 (.gpr 5) = result ctx.table ctx.id slots ∧
      (HasImage entry s.mem → Executed entry s (loopPCs ctx.id slots) t (loopReads ctx slots) []) := by
  induction links generalizing s fuel with
  | empty =>
    let checked := executeAt entry 5 (executeAt entry 4 s)
    obtain ⟨checkedPC, checkedContext, checkedLive, checkedCursor, _⟩ := sentinel_check entry s
    have done : checked.pc = entry + 52#64 := by
      have sent : s.readReg64 (.gpr 5) = noneWord := cursor
      rw [checkedPC, if_pos sent, pc, BitVec.add_assoc]
      rfl
    refine ⟨checked, ?_, done, checkedLive.trans live, checkedContext.trans context, checkedCursor.trans cursor, ?_⟩
    · cases fuel <;> simp only [findLoop, show (executeAt entry 5 (executeAt entry 4 s)).pc = _ from done, if_true] <;> rfl
    · intro imageAt
      exact sentinel_exec entry s ⟨imageAt, live, pc⟩
  | @cons headSlot tail bound nonsentinel idAt nextAt linked ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have enoughTail : tail.length ≤ fuel := by simpa using enough
      let checked := executeAt entry 5 (executeAt entry 4 s)
      obtain ⟨checkedPC, checkedContext, checkedLive, checkedCursor, checkedStride⟩ := sentinel_check entry s
      have checkedAt : checked.pc = entry + 24#64 := by
        have real : s.readReg64 (.gpr 5) ≠ noneWord := cursor ▸ nonsentinel
        rw [checkedPC, if_neg real, pc, BitVec.add_assoc]
        rfl
      have notDone : checked.pc ≠ entry + 52#64 := by rw [checkedAt]; bv_omega
      have checkedIdx : checked.readReg64 (.gpr 5) = headSlot.index := checkedCursor.trans cursor
      have checkedCtx : loopContext checked = ctx := checkedContext.trans context
      let addressed := slot entry checked
      obtain ⟨indexed, addr, addressPC, addressCtx, addressLive, addressStride⟩ :=
        slot_address entry checked (checkedStride.trans stride)
      have slotCtx : loopContext addressed = ctx := addressCtx.trans checkedCtx
      have slotAddr : addressed.readReg64 (.gpr 7) = ctx.address headSlot.index := by
        rw [addr, ← show (loopContext checked).state = checked.readReg64 (.gpr 0) from rfl,
          ← show (loopContext checked).table = checked.readReg64 (.gpr 4) from rfl, checkedCtx, checkedIdx]
        rfl
      have memory : addressed.mem = ctx.memory := congrArg LoopContext.memory slotCtx
      have query : addressed.readReg64 (.gpr 2) = ctx.id := congrArg LoopContext.id slotCtx
      have allowedID : addressed.mem.canRead (addressed.readReg64 (.gpr 7) + 32) 8 = true := by
        rw [memory, slotAddr]
        exact (readable headSlot.index bound).1
      let compared := checkID entry addressed
      obtain ⟨comparedPC, comparedCtx, comparedLive, comparedIdx, comparedStride, comparedAddr⟩ :=
        id_check entry addressed allowedID
      have cmpCtx : loopContext compared = ctx := comparedCtx.trans slotCtx
      have cmpLive : compared.status = .Running := comparedLive.trans (addressLive.trans (checkedLive.trans live))
      have cmpAddress : compared.readReg64 (.gpr 7) = ctx.address headSlot.index := comparedAddr.trans slotAddr
      have cmpMem : compared.mem = ctx.memory := congrArg LoopContext.memory cmpCtx
      have cmpAt : compared.pc =
          if headSlot.id = ctx.id then entry + 52#64 else entry + 44#64 := by
        rw [comparedPC, memory, slotAddr, query, addressPC, checkedAt]
        change (if ctx.readTable.id headSlot.index = ctx.id then _ else _) = _
        rw [idAt]
        simp only [BitVec.add_assoc]
        rfl
      have atOffset : compared.readReg64 (.gpr 5) = StreamAt.result ctx.table headSlot.index := by
        rw [comparedIdx, indexed,
          ← show (loopContext checked).table = checked.readReg64 (.gpr 4) from rfl, checkedCtx, checkedIdx]
      have unfoldLoop : findLoop entry (fuel + 1) s = if compared.pc = entry + 52#64 then
          some compared else findLoop entry fuel (executeAt entry 12 (executeAt entry 11 compared)) := by
        rw [findLoop]
        exact if_neg notDone
      have runPrefix (imageAt : HasImage entry s.mem) :
          Executed entry s [16,20,24,28,32,36,40] compared
            [(ctx.address headSlot.index + 32,8)] [] := by
        have executedCheck := sentinel_exec entry s ⟨imageAt, live, pc⟩
        have checkedImage : HasImage entry checked.mem := by
          change HasImage entry (loopContext checked).memory
          rw [checkedCtx, ← congrArg LoopContext.memory context]
          exact imageAt
        have executedSlot := address_exec entry checked ⟨checkedImage, checkedLive.trans live, checkedAt⟩
        have sliceImage : HasImage entry addressed.mem := by
          rw [memory, ← congrArg LoopContext.memory context]
          exact imageAt
        have slotPC : addressed.pc = entry + 32#64 := by
          rw [addressPC, checkedAt, BitVec.add_assoc]
          rfl
        have executedId := compare_exec entry addressed
          ⟨sliceImage, addressLive.trans (checkedLive.trans live), slotPC⟩ allowedID
        rw [slotAddr] at executedId
        exact join executedCheck (join executedSlot executedId)
      by_cases hit : headSlot.id = ctx.id
      · have done := cmpAt.trans (if_pos hit)
        refine ⟨compared, ?_, done, cmpLive, cmpCtx, ?_, ?_⟩
        · rw [unfoldLoop, if_pos done]
        · simpa [result, first, hit] using atOffset
        · intro imageAt
          simpa [loopPCs, loopReads, scanWords, LoopContext.address, hit] using runPrefix imageAt
      · have notDone := cmpAt.trans (if_neg hit)
        have branch : compared.pc ≠ entry + 52#64 := by rw [notDone]; bv_omega
        have nextReadable : compared.mem.canRead (compared.readReg64 (.gpr 7) + 24) 8 = true := by
          rw [cmpMem, cmpAddress]
          exact (readable headSlot.index bound).2
        let next := executeAt entry 12 (executeAt entry 11 compared)
        have nextEq : next = _ := follow_next entry compared nextReadable
        have nextPC : next.pc = entry + 16#64 := by
          rw [nextEq]
          change compared.pc - 28#64 = _
          rw [notDone]
          bv_omega
        have nextContext : loopContext next = ctx := by rw [nextEq]; exact cmpCtx
        have nextLive : next.status = .Running := by rw [nextEq]; exact cmpLive
        have nextIndex : next.readReg64 (.gpr 5) = head tail := by
          rw [nextEq]
          have updated : (compared.writeReg64 (.gpr 5)
              (compared.mem.read64 (compared.readReg64 (.gpr 7) + 24))).readReg64 (.gpr 5) =
              compared.mem.read64 (compared.readReg64 (.gpr 7) + 24) := by
            simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
          change (compared.writeReg64 (.gpr 5) _).readReg64 (.gpr 5) = _
          rw [updated, cmpMem, cmpAddress]
          exact nextAt
        have nextStride : next.readReg64 (.gpr 6) = 352 := by
          rw [nextEq]
          exact comparedStride.trans (addressStride.trans (checkedStride.trans stride))
        obtain ⟨out, run, outPC, outLive, outContext, outWord, trace⟩ :=
          ih fuel enoughTail next nextContext nextLive nextPC nextIndex nextStride
        refine ⟨out, ?_, outPC, outLive, outContext, ?_, ?_⟩
        · rw [unfoldLoop, if_neg branch]
          exact run
        · simpa [result, first, hit] using outWord
        · intro imageAt
          have cmpImage : HasImage entry compared.mem := by
            rw [cmpMem, ← congrArg LoopContext.memory context]
            exact imageAt
          have nextImage : HasImage entry next.mem := by rw [nextEq]; exact cmpImage
          have followed := next_exec entry compared ⟨cmpImage, cmpLive, notDone⟩ nextReadable
          rw [cmpAddress] at followed
          simpa only [loopPCs, loopReads, scanWords, LoopContext.address, if_neg hit, List.cons_append, List.nil_append] using
            join (runPrefix imageAt) (join followed (trace nextImage))

def entryContext (s : State) : LoopContext :=
  {loopContext s with
    table := s.mem.read64 (s.readReg64 (.gpr 0) + 928)
    id := s.mem.read64 (s.readReg64 (.gpr 2))}

def runLeaf (entry : Word) (fuel : Nat) (s : State) : Option State :=
  (findLoop entry fuel (loadInputs entry s)).map (returnResult entry)

/-- The pinned AArch64 instruction sequence returns the reference word
    using the documented readable inputs and eight-byte output. -/
theorem runLeaf_correct (entry : Word) (count : Nat) (slots : List Slot) (s : State)
    (pc : s.pc = entry) (live : s.status = .Running)
    (tableOK : s.mem.canRead (s.readReg64 (.gpr 0) + 928) 8 = true)
    (headOK : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true)
    (idOK : s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true)
    (outputOK : s.mem.canWrite (s.readReg64 (.gpr 3)) 8 = true)
    (valid : Valid (entryContext s).readTable count slots)
    (headWord : s.mem.read64 (s.readReg64 (.gpr 1)) = head slots)
    (readable : ∀ i : Word, i.toNat < count →
      s.mem.canRead ((entryContext s).address i + 32) 8 = true ∧
      s.mem.canRead ((entryContext s).address i + 24) 8 = true) :
    ∃ t, runLeaf entry count s = some t ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = 0 ∧ t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧
      saved t = saved s ∧ ambient t = ambient s ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 3)) (result (entryContext s).table (entryContext s).id slots) ∧
      (HasImage entry s.mem →
        (∀ i j, i < 64 → j < 8 → entry + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 3) + BitVec.ofNat 64 j) →
        Executed entry s ([0,4,8,12] ++ loopPCs (entryContext s).id slots ++ [52,56,60]) t
          ([(s.readReg64 (.gpr 0) + 928,8),(s.readReg64 (.gpr 1),8),(s.readReg64 (.gpr 2),8)] ++
            loopReads (entryContext s) slots) [(s.readReg64 (.gpr 3),8)]) := by
  let ready := loadInputs entry s
  obtain ⟨ctx, state, atLoop, cursor, stride⟩ := initial_words entry s tableOK headOK idOK
  rw [pc] at atLoop
  obtain ⟨resolved, walk, resolvedPC, resolvedLive, resolvedCtx, offset, trace⟩ :=
    findLoop_correct entry count (entryContext s) slots valid.linked readable count (length_bound_of_acyclic valid.linked valid.acyclic)
      ready ctx (state.trans live) atLoop (cursor.trans headWord) stride
  have mem : resolved.mem = s.mem := congrArg LoopContext.memory resolvedCtx
  have link : resolved.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) := congrArg LoopContext.link resolvedCtx
  have output : resolved.readReg64 (.gpr 3) = s.readReg64 (.gpr 3) := congrArg LoopContext.output resolvedCtx
  have stack : resolved.sp = s.sp := congrArg LoopContext.stack resolvedCtx
  have writable : resolved.mem.canWrite (resolved.readReg64 (.gpr 3)) 8 = true := by
    rw [mem, output]
    exact outputOK
  obtain ⟨status, running, sp, continuation, savedRegs, machineFrame, stored⟩ := output_return entry resolved writable
  refine ⟨returnResult entry resolved, ?_, running.trans resolvedLive, status,
    continuation.trans link, sp.trans stack, savedRegs.trans (congrArg LoopContext.saved resolvedCtx),
    machineFrame.trans (congrArg LoopContext.ambient resolvedCtx), ?_, ?_⟩
  · unfold runLeaf
    rw [walk]
    rfl
  · rw [stored, mem, output, offset]
  · intro imageAt separate
    have loaded : readyAt entry s 0 := ⟨imageAt, live, by simpa using pc⟩
    have executedPrologue := entry_exec entry s loaded tableOK headOK idOK
    have readyImage : HasImage entry ready.mem := by
      change HasImage entry (loopContext ready).memory
      rw [ctx]
      exact imageAt
    have resolvedImage : HasImage entry resolved.mem := by rw [mem]; exact imageAt
    have apart : ∀ i j, i < 64 → j < 8 →
        entry + BitVec.ofNat 64 i ≠ resolved.readReg64 (.gpr 3) + BitVec.ofNat 64 j := by rw [output]; exact separate
    have returned := return_exec entry resolved ⟨resolvedImage, resolvedLive, resolvedPC⟩ writable apart
    rw [output] at returned
    simpa using join (join executedPrologue (trace readyImage)) returned

end Quic.StreamFind.ARM64
