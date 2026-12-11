import Proofs.QuicStreamFindX86Steps

namespace Quic.StreamFind.X86_64

open X86
set_option maxHeartbeats 3000000

def LoopContext.readTable (c : LoopContext) : Table where
  id index := c.memory.readSize .q (c.state + StreamAt.result c.table index + 32)
  next index := c.memory.readSize .q (c.state + StreamAt.result c.table index + 24)

def findLoop (entry : Val) : Nat → Cpu → Option Cpu
  | 0, s =>
    let checked := executeAt 17 (executeAt 13 s)
    if checked.rip = entry + 45#64 then some checked else none
  | fuel + 1, s =>
    let checked := executeAt 17 (executeAt 13 s)
    if checked.rip = entry + 45#64 then some checked
    else
      let slot := executeAt 29 (executeAt 26 (executeAt 19 checked))
      let compared := executeAt 37 (executeAt 33 slot)
      if compared.rip = entry + 45#64 then some compared
      else findLoop entry fuel (executeAt 43 (executeAt 39 compared))

private theorem no_alias (entry : Val) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) :
    entry + BitVec.ofNat 64 a ≠ entry + BitVec.ofNat 64 b := by
  intro eq
  have same := congrArg (fun v : Val => (v - entry).toNat) eq
  change (entry + BitVec.ofNat 64 a - entry).toNat = (entry + BitVec.ofNat 64 b - entry).toNat at same
  rw [BitVec.add_comm entry, BitVec.add_sub_cancel,
      BitVec.add_comm entry, BitVec.add_sub_cancel] at same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at same
  exact h same

theorem findLoop_correct (entry : Val) (count : Nat) (maxCount : count ≤ 1048576)
    (back : canonical (entry + 13#64) = true) (exit : canonical (entry + 45#64) = true)
    (ctx : LoopContext) (slots : List Slot) (links : Links ctx.readTable count slots)
    (fuel : Nat) (enough : slots.length ≤ fuel) (s : Cpu)
    (context : loopContext s = ctx) (live : s.ms = none)
    (pc : s.rip = entry + 13#64) (cursor : s.regs.rax = head slots) :
    ∃ t, findLoop entry fuel s = some t ∧
      t.rip = entry + 45#64 ∧ t.ms = none ∧ loopContext t = ctx ∧
      t.regs.rax = result ctx.table ctx.query slots := by
  have check (s : Cpu) (live : s.ms = none) (pc : s.rip = entry + 13#64) :
      executeAt 17 (executeAt 13 s) =
        {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := if s.regs.rax = noneWord then entry + 45#64 else entry + 19#64} := by
    have sentinelTarget : canonical (s.rip + 32#64) = true := by
      rw [pc, BitVec.add_assoc]
      exact exit
    rw [sentinel_check s live sentinelTarget, pc]
    by_cases none : s.regs.rax = noneWord <;> simp [none, BitVec.add_assoc]
  induction links generalizing s fuel with
  | empty =>
    have sent : s.regs.rax = noneWord := cursor
    have checkedEq : executeAt 17 (executeAt 13 s) =
        {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := entry + 45#64} := by
      rw [check s live pc, if_pos sent]
    refine ⟨{s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := entry + 45#64}, ?_, rfl, live, context, ?_⟩
    · cases fuel <;> simp [findLoop, checkedEq]
    · exact sent
  | @cons slot tail bound nonempty idAt nextAt remaining ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have enoughTail : tail.length ≤ fuel := by simpa using enough
      have cursorAt : s.regs.rax = slot.index := cursor
      have nonnil : s.regs.rax ≠ noneWord := cursorAt ▸ nonempty
      have checkedEq : executeAt 17 (executeAt 13 s) =
          {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := entry + 19#64} := by
        rw [check s live pc, if_neg nonnil]
      let c := {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := entry + 19#64}
      let slice := executeAt 29 (executeAt 26 (executeAt 19 c))
      obtain ⟨relative, address, pcAddress, sameCtx, sliceLive⟩ :=
        slot_address c live (by change s.regs.rax.toNat < 1048576; rw [cursorAt]; omega)
      have pcCmp : slice.rip = entry + 33#64 := by
        rw [pcAddress]
        change entry + 19#64 + 14#64 = _
        rw [BitVec.add_assoc]
        rfl
      have target : canonical (slice.rip + 12#64) = true := by
        rw [pcCmp, BitVec.add_assoc]
        exact exit
      have stateEq : s.regs.rdi = ctx.state := congrArg LoopContext.state context
      have tableEq : s.regs.r8 = ctx.table := congrArg LoopContext.table context
      have queryEq : slice.regs.rdx = ctx.query := congrArg LoopContext.query (sameCtx.trans context)
      have memEq : slice.mem = ctx.memory := congrArg LoopContext.memory (sameCtx.trans context)
      have slotAddress : slice.regs.r9 = ctx.state + StreamAt.result ctx.table slot.index := by
        rw [address]
        change s.regs.rdi + StreamAt.result s.regs.r8 s.regs.rax = _
        rw [stateEq, tableEq, cursorAt]
      have idRead : slice.mem.readSize .q (slice.regs.r9 + 32) = slot.id := by
        rw [memEq, slotAddress]
        exact idAt
      have nextRead : slice.mem.readSize .q (slice.regs.r9 + 24) = head tail := by
        rw [memEq, slotAddress]
        exact nextAt
      have checkedNotDone : entry + 19#64 ≠ entry + 45#64 :=
        no_alias entry 19 45 (by decide) (by decide) (by decide)
      have atOffset : slice.regs.rax = StreamAt.result ctx.table slot.index := by
        rw [relative]
        change StreamAt.result s.regs.r8 s.regs.rax = _
        rw [tableEq, cursorAt]
      let compared := executeAt 37 (executeAt 33 slice)
      have cmp := id_check slice sliceLive target
      change compared = _ at cmp
      rw [idRead, queryEq, pcCmp, BitVec.add_assoc, BitVec.add_assoc] at cmp
      have cmpLive : compared.ms = none := by rw [cmp]; exact sliceLive
      have cmpCtx : loopContext compared = ctx := by rw [cmp]; exact sameCtx.trans context
      have loopEq : findLoop entry (fuel + 1) s =
          if compared.rip = entry + 45#64 then some compared
          else findLoop entry fuel (executeAt 43 (executeAt 39 compared)) := by
        rw [findLoop, checkedEq]
        exact if_neg checkedNotDone
      by_cases hit : slot.id = ctx.query
      · have cmpPC : compared.rip = entry + 45#64 := by
          rw [cmp]
          simp [hit]
        refine ⟨compared, ?_, cmpPC, cmpLive, cmpCtx, ?_⟩
        · rw [loopEq, if_pos cmpPC]
        · rw [cmp]
          simpa [result, first, hit] using atOffset
      · have cmpPC : compared.rip = entry + 39#64 := by
          rw [cmp]
          simp [hit]
        have targetBack : canonical (compared.rip - 26#64) = true := by
          rw [cmpPC, show entry + 39#64 - 26#64 = entry + 13#64 by bv_omega]
          exact back
        let next := executeAt 43 (executeAt 39 compared)
        have nextEq := follow_next compared cmpLive targetBack
        change next = _ at nextEq
        have nextPC : next.rip = entry + 13#64 := by
          rw [nextEq]
          exact show compared.rip - 26#64 = _ from by rw [cmpPC]; bv_omega
        have nextCtx : loopContext next = ctx := by rw [nextEq]; exact cmpCtx
        have nextLive : next.ms = none := by rw [nextEq]; exact cmpLive
        have nextIndex : next.regs.rax = head tail := by rw [nextEq, cmp]; exact nextRead
        obtain ⟨t, run, tPC, tLive, tCtx, tWord⟩ :=
          ih fuel enoughTail next nextCtx nextLive nextPC nextIndex
        have cmpNotDone : compared.rip ≠ entry + 45#64 := by
          rw [cmpPC]
          exact no_alias entry 39 45 (by decide) (by decide) (by decide)
        refine ⟨t, ?_, tPC, tLive, tCtx, ?_⟩
        · rw [loopEq, if_neg cmpNotDone]
          exact run
        · simpa [result, first, hit] using tWord

def entryContext (s : Cpu) : LoopContext :=
  {loopContext s with
    table := s.mem.readSize .q (s.regs.rdi + 928)
    query := s.mem.readSize .q s.regs.rdx}

def runLeaf (entry : Val) (fuel : Nat) (s : Cpu) : Option Cpu :=
  (findLoop entry fuel (executeAt 10 (executeAt 7 (executeAt 0 s)))).map fun t =>
    executeAt 50 (executeAt 48 (executeAt 45 t))

/-- The pinned x86 instruction sequence produces the reference output and
    returns successfully with the inbound stack address and saved GPRs. -/
theorem runLeaf_correct (entry : Val) (count : Nat) (slots : List Slot) (s : Cpu)
    (pc : s.rip = entry) (live : s.ms = none)
    (back : canonical (entry + 13#64) = true) (exit : canonical (entry + 45#64) = true)
    (valid : Valid (entryContext s).readTable count slots)
    (headWord : s.mem.readSize .q s.regs.rsi = head slots)
    (returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j) :
    ∃ t, runLeaf entry count s = some t ∧ t.ms = none ∧ t.regs.rax = 0 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      (loopContext t).saved = (loopContext s).saved ∧
      t.mem = s.mem.writeSize .q s.regs.rcx (result (entryContext s).table (entryContext s).query slots) := by
  let prologue := executeAt 10 (executeAt 7 (executeAt 0 s))
  have prologueEq := initial_words s live
  change prologue = _ at prologueEq
  have prologueContext : loopContext prologue = entryContext s := by rw [prologueEq]; rfl
  have prologueLive : prologue.ms = none := by rw [prologueEq]; exact live
  have prologuePC : prologue.rip = entry + 13#64 := by rw [prologueEq, pc]; rfl
  have prologueCursor : prologue.regs.rax = head slots := by rw [prologueEq]; exact headWord
  obtain ⟨resolved, walk, _, resolvedLive, resolvedCtx, word⟩ :=
    findLoop_correct entry count valid.countBound back exit (entryContext s) slots valid.linked count
      valid.lengthBound prologue prologueContext prologueLive prologuePC prologueCursor
  let stored := executeAt 45 resolved
  have storedEq := write_offset resolved resolvedLive
  change stored = _ at storedEq
  have storedLive : stored.ms = none := by rw [storedEq]; exact resolvedLive
  let cleared := executeAt 48 stored
  have clearEq := clear_status stored storedLive
  change cleared = _ at clearEq
  have clearLive : cleared.ms = none := by rw [clearEq]; exact storedLive
  have output : resolved.regs.rcx = s.regs.rcx := congrArg LoopContext.output resolvedCtx
  have stack : resolved.regs.rsp = s.regs.rsp := congrArg LoopContext.stack resolvedCtx
  have mem : resolved.mem = s.mem := congrArg LoopContext.memory resolvedCtx
  have restored : cleared.mem.readSize .q cleared.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [clearEq, storedEq]
    change (resolved.mem.writeSize .q resolved.regs.rcx resolved.regs.rax).readSize .q resolved.regs.rsp = _
    rw [mem, output, stack]
    exact Quic.Rd8.X86_64.output_preserves_return _ _ _ _ apart
  let finished := executeAt 50 cleared
  have returnTarget : canonical (cleared.mem.readSize .q cleared.regs.rsp) = true := by
    rw [restored]
    exact returnAddress
  have finishedEq : finished = _ := return_to cleared clearLive returnTarget
  refine ⟨finished, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold runLeaf
    change (findLoop entry count prologue).map _ = _
    rw [walk]
    rfl
  · rw [finishedEq]; exact clearLive
  · rw [finishedEq, clearEq]; rfl
  · rw [finishedEq]; exact restored
  · rw [finishedEq, clearEq, storedEq]
    change resolved.regs.rsp + 8 = _
    rw [stack]
  · rw [finishedEq, clearEq, storedEq]
    change (loopContext resolved).saved = (entryContext s).saved
    exact congrArg LoopContext.saved resolvedCtx
  · rw [finishedEq, clearEq, storedEq]
    change resolved.mem.writeSize .q resolved.regs.rcx resolved.regs.rax = _
    rw [mem, output, word]

end Quic.StreamFind.X86_64
