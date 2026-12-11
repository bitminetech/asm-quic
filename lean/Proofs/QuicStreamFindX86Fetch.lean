import Proofs.QuicStreamFindX86Steps

namespace Quic.StreamFind.X86_64

open X86

theorem Fetched.join {entry : Val} {s middle t : Cpu} {xs ys : List Event}
    (before : Fetched entry s xs middle) (after : Fetched entry middle ys t) :
    Fetched entry s (xs ++ ys) t := by
  induction before with
  | done _ => exact after
  | step live code _ ih => exact .step live code (ih after)

theorem Fetched.deterministic {entry : Val} {s a b : Cpu} {xs ys : List Event}
    (left : Fetched entry s xs a) (right : Fetched entry s ys b) (len : xs.length = ys.length) :
    a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done _ => cases right <;> simp_all
  | step _ code _ ih =>
    cases right with
    | done => simp at len
    | step _ other rest =>
      cases Option.some.inj (code.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

/-- Completion stops on the first arrival at the supplied continuation. -/
def Complete (entry resume : Val) (s : Cpu) (events : List Event) (t : Cpu) : Prop :=
  Fetched entry s events t ∧ t.rip = resume ∧ ∀ event ∈ events, event.1 ≠ resume

theorem Complete.deterministic {entry resume : Val} {s x y : Cpu} {xs ys : List Event}
    (left : Complete entry resume s xs x) (right : Complete entry resume s ys y) :
    xs = ys ∧ x = y := by
  obtain ⟨leftRun, leftPC, leftOpen⟩ := left
  induction leftRun generalizing ys y with
  | done initial =>
    obtain ⟨rightRun, _, rightOpen⟩ := right
    cases rightRun with
    | done => exact ⟨rfl, rfl⟩
    | step _ _ _ => exact (rightOpen _ List.mem_cons_self leftPC).elim
  | step _ code rest ih =>
    obtain ⟨rightRun, rightPC, rightOpen⟩ := right
    cases rightRun with
    | done => exact (leftOpen _ List.mem_cons_self rightPC).elim
    | step _ other rightRest =>
      cases Option.some.inj (code.symm.trans other)
      obtain ⟨tail, result⟩ := ih ⟨rightRest, rightPC,
        fun event member => rightOpen event (List.mem_cons_of_mem _ member)⟩
        leftPC (fun event member => leftOpen event (List.mem_cons_of_mem _ member))
      exact ⟨congrArg _ tail, result⟩

def loadedAt (entry : Val) (s : Cpu) (offset : Nat) : Prop :=
  imageInMemory entry s.mem = image .linuxX86 ∧
  s.rip = entry + BitVec.ofNat 64 offset ∧ s.ms = none

theorem one {entry : Val} {s : Cpu} {off : Nat} (premise : loadedAt entry s off)
    (site : off ∈ x86InstructionOffsets) :
    Fetched entry s [observe s (instructionAt off)] (executeAt off s) :=
  .step premise.2.2 (fetchSelected .linuxX86 (Or.inl rfl) entry s off site premise.1 premise.2.1)
    (.done _)

theorem stableImage (entry output value : Val) (m : Mem)
    (loaded : imageInMemory entry m = image .linuxX86)
    (apart : ∀ i j, i < 51 → j < 8 →
      entry + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    imageInMemory entry (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold imageInMemory
  apply List.map_congr_left
  intro i membership
  exact congrArg UInt8.ofBitVec
    (Quic.Rd8.X86_64.writeOutput_frame m output _ value (fun j hj =>
      apart i j (List.mem_range.mp membership) hj))

theorem Executed.one (entry : Val) (s : Cpu) (offset : Nat)
    (entryAt : loadedAt entry s offset) (valid : offset ∈ x86InstructionOffsets) :
    Executed entry s [offset] (executeAt offset s)
      (observe s (instructionAt offset)).2.1.toList (observe s (instructionAt offset)).2.2.toList :=
  ⟨[observe s (instructionAt offset)], Quic.StreamFind.X86_64.one entryAt valid,
    by simpa [observe] using entryAt.2.1, by simp [reads], by simp [writes]⟩

theorem Executed.join {entry : Val} {s m t : Cpu} {xs ys : List Nat} {lr rr lw rw : List (Val × Nat)}
    (a : Executed entry s xs m lr lw) (b : Executed entry m ys t rr rw) :
    Executed entry s (xs ++ ys) t (lr ++ rr) (lw ++ rw) := by
  obtain ⟨left, before, leftPCs, leftReads, leftWrites⟩ := a
  obtain ⟨right, after, rightPCs, rightReads, rightWrites⟩ := b
  refine ⟨left ++ right, before.join after, ?_, ?_, ?_⟩
  · simp [leftPCs, rightPCs]
  · simp [reads, ← leftReads, ← rightReads]
  · simp [writes, ← leftWrites, ← rightWrites]

set_option linter.unusedSimpArgs false

private theorem immCompare (s : Cpu) (loaded : s.ms = none) :
    executeAt 13 s =
      {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := s.rip + 4} := by
  change X86.step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s = _
  simp [X86.step, Cpu.stopped, loaded, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc,
    Size.mask, Quic.Rd8.X86_64.allOnes]

theorem sentinel_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 13) :
    Executed entry s [13,17] (executeAt 17 (executeAt 13 s)) [] [] := by
  have branch : loadedAt entry (executeAt 13 s) 17 := by
    rw [immCompare s start.2.2]
    refine ⟨start.1, ?_, start.2.2⟩
    change s.rip + 4#64 = entry + 17#64
    rw [show s.rip = entry + 13#64 from start.2.1, BitVec.add_assoc]
    rfl
  exact (Executed.one entry s 13 start (by decide)).join
    (Executed.one entry (executeAt 13 s) 17 branch (by decide))

private theorem compareMemory (s : Cpu) (live : s.ms = none) :
    executeAt 33 s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r9 + 32)) s.regs.rdx s.flags, rip := s.rip + 4} := by
  change X86.step ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.reg .rdx), 4⟩ s = _
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Value.trunc, Size.mask, Quic.Rd8.X86_64.allOnes]

theorem compare_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 33) :
    Executed entry s [33,37] (executeAt 37 (executeAt 33 s)) [(s.regs.r9 + 32, 8)] [] := by
  have branch : loadedAt entry (executeAt 33 s) 37 := by
    rw [compareMemory s start.2.2]
    refine ⟨start.1, ?_, start.2.2⟩
    change s.rip + 4#64 = entry + 37#64
    rw [show s.rip = entry + 33#64 from start.2.1, BitVec.add_assoc]
    rfl
  have run := (Executed.one entry s 33 start (by decide)).join
    (Executed.one entry (executeAt 33 s) 37 branch (by decide))
  change Executed entry s [33,37] (executeAt 37 (executeAt 33 s))
    [(Ea.addr {base := some .r9, disp := 32} s (s.rip + 4),8)] [] at run
  simpa [Ea.addr, Ea.offset, Regs.get] using run

private theorem loadNext (s : Cpu) (live : s.ms = none) :
    executeAt 39 s =
      {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r9 + 24)}, rip := s.rip + 4} := by
  change X86.step ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 24}), 4⟩ s = _
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
    Regs.set, Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes]

theorem next_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 39) :
    Executed entry s [39,43] (executeAt 43 (executeAt 39 s)) [(s.regs.r9 + 24, 8)] [] := by
  have branch : loadedAt entry (executeAt 39 s) 43 := by
    rw [loadNext s start.2.2]
    refine ⟨start.1, ?_, start.2.2⟩
    change s.rip + 4#64 = entry + 43#64
    rw [show s.rip = entry + 39#64 from start.2.1, BitVec.add_assoc]
    rfl
  have run := (Executed.one entry s 39 start (by decide)).join
    (Executed.one entry (executeAt 39 s) 43 branch (by decide))
  change Executed entry s [39,43] (executeAt 43 (executeAt 39 s))
    [(Ea.addr {base := some .r9, disp := 24} s (s.rip + 4),8)] [] at run
  simpa [Ea.addr, Ea.offset, Regs.get] using run

private theorem addTable (s : Cpu) (live : s.ms = none) :
    executeAt 26 s =
      {s with regs := {s.regs with rax := s.regs.rax + s.regs.r8}, flags := Flags.add .q s.regs.rax s.regs.r8 s.flags, rip := s.rip + 3} := by
  change X86.step ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ s = _
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, Flags.addResult,
    Quic.Rd8.X86_64.allOnes]

theorem address_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 19)
    (range : s.regs.rax.toNat < 1048576) :
    Executed entry s [19,26,29] (executeAt 29 (executeAt 26 (executeAt 19 s))) [] [] := by
  let scaled := executeAt 19 s
  have scaledEq : scaled = strideState s := stride_effect s start.2.2 range
  have term : loadedAt entry scaled 26 := by
    rw [scaledEq]
    refine ⟨start.1, ?_, start.2.2⟩
    change s.rip + 7#64 = entry + 26#64
    rw [show s.rip = entry + 19#64 from start.2.1, BitVec.add_assoc]
    rfl
  have address : loadedAt entry (executeAt 26 scaled) 29 := by
    rw [addTable scaled term.2.2]
    refine ⟨term.1, ?_, term.2.2⟩
    change scaled.rip + 3#64 = entry + 29#64
    rw [show scaled.rip = entry + 26#64 from term.2.1, BitVec.add_assoc]
    rfl
  exact (Executed.one entry s 19 start (by decide)).join
    ((Executed.one entry scaled 26 term (by decide)).join
      (Executed.one entry (executeAt 26 scaled) 29 address (by decide)))

theorem entry_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 0) :
    Executed entry s [0,7,10] (executeAt 10 (executeAt 7 (executeAt 0 s)))
      [(s.regs.rdi + 928,8),(s.regs.rsi,8),(s.regs.rdx,8)] [] := by
  have first : executeAt 0 s =
      {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rdi + 928)}, rip := s.rip + 7} := by
    change X86.step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 928}), 7⟩ s = _
    simp [X86.step, Cpu.stopped, start.2.2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      Quic.Rd8.X86_64.allOnes]
  let pre := executeAt 0 s
  have head : loadedAt entry pre 7 := by
    change loadedAt entry (executeAt 0 s) 7
    rw [first]
    refine ⟨start.1, ?_, start.2.2⟩
    change s.rip + 7#64 = entry + 7#64
    have atEntry : s.rip = entry := by simpa using start.2.1
    rw [atEntry]
  have second : executeAt 7 pre =
      {pre with regs := {pre.regs with rax := pre.mem.readSize .q pre.regs.rsi}, rip := pre.rip + 3} := by
    change X86.step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ pre = _
    simp [X86.step, Cpu.stopped, head.2.2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      Quic.Rd8.X86_64.allOnes]
  have query : loadedAt entry (executeAt 7 pre) 10 := by
    rw [second]
    refine ⟨head.1, ?_, head.2.2⟩
    change pre.rip + 3#64 = entry + 10#64
    rw [show pre.rip = entry + 7#64 from head.2.1, BitVec.add_assoc]
    rfl
  have run := (Executed.one entry s 0 start (by decide)).join
    ((Executed.one entry pre 7 head (by decide)).join
      (Executed.one entry (executeAt 7 pre) 10 query (by decide)))
  change Executed entry s [0,7,10] (executeAt 10 (executeAt 7 pre))
    [(Ea.addr {base := some .rdi, disp := 928} s (s.rip + 7), 8),
     (Ea.addr {base := some .rsi} pre (pre.rip + 3), 8),
     (Ea.addr {base := some .rdx} (executeAt 7 pre) ((executeAt 7 pre).rip + 3), 8)] [] at run
  have headReg : pre.regs.rsi = s.regs.rsi := by change (executeAt 0 s).regs.rsi = _; rw [first]
  have preID : pre.regs.rdx = s.regs.rdx := by change (executeAt 0 s).regs.rdx = _; rw [first]
  have queryReg : (executeAt 7 pre).regs.rdx = s.regs.rdx := by rw [second]; exact preID
  simpa [Ea.addr, Ea.offset, Regs.get, headReg, queryReg] using run

theorem return_exec (entry : Val) (s : Cpu) (start : loadedAt entry s 45)
    (separate : ∀ i j, i < 51 → j < 8 →
      entry + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j) :
    Executed entry s [45,48,50] (executeAt 50 (executeAt 48 (executeAt 45 s)))
      [(s.regs.rsp,8)] [(s.regs.rcx,8)] := by
  let stored := executeAt 45 s
  have storedEq : stored = _ := write_offset s start.2.2
  have cleared : loadedAt entry stored 48 := by
    rw [storedEq]
    refine ⟨stableImage entry s.regs.rcx s.regs.rax s.mem start.1 separate, ?_, start.2.2⟩
    change s.rip + 3#64 = entry + 48#64
    rw [show s.rip = entry + 45#64 from start.2.1, BitVec.add_assoc]
    rfl
  have resumed : loadedAt entry (executeAt 48 stored) 50 := by
    rw [clear_status stored cleared.2.2]
    refine ⟨cleared.1, ?_, cleared.2.2⟩
    change stored.rip + 2#64 = entry + 50#64
    rw [show stored.rip = entry + 48#64 from cleared.2.1, BitVec.add_assoc]
    rfl
  have run := (Executed.one entry s 45 start (by decide)).join
    ((Executed.one entry stored 48 cleared (by decide)).join
      (Executed.one entry (executeAt 48 stored) 50 resumed (by decide)))
  change Executed entry s [45,48,50] (executeAt 50 (executeAt 48 stored))
    [((executeAt 48 stored).regs.rsp,8)] [(Ea.addr {base := some .rcx} s (s.rip + 3),8)] at run
  have stack : (executeAt 48 stored).regs.rsp = s.regs.rsp := by
    rw [clear_status stored cleared.2.2, storedEq]
    rfl
  simpa [Ea.addr, Ea.offset, Regs.get, stack] using run

end Quic.StreamFind.X86_64
