import Expected.QuicCloseTimerX86_64Suffix
import Proofs.QuicCloseTimerX86_64Prefix

/-! Instruction effect lemmas adapted from the checked x86-64 PTO proof. -/
namespace Quic.CloseTimer.X86_64
open X86
open Quic.PTOPeriodUncapped (Event apart)
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 4096
set_option maxHeartbeats 200000

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem zero (a b : BitVec 64) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private def move (s : Cpu) (r : GPR) (v pc : Word) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem loadWord (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Word))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView]
  try (cases d <;> rfl)

private def compare (s : Cpu) (lhs rhs pc : Word) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

private theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem jumpSkip (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

private theorem jumpTake (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + (↑disp : Word)) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + (↑disp : Word)} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem fetched (base : Word) (offset : Nat) (s t : Cpu) (i : Instr) (ev : Event)
    (image : memoryImage base s.mem = byteImage) (life : s.ms = none)
    (pc : s.rip = address base offset) (decodes : decode (byteImage.drop offset) = some i)
    (bound : offset < 2^64) (observation : observe i s = ev) (exec : step i s = t) :
    Fetched base s [ev] t := by
  have read : fetch base s = some i := by
    unfold fetch
    rw [image, pc]
    have cancels : address base offset - base = BitVec.ofNat 64 offset := by unfold address; bv_omega
    rw [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact decodes
  rw [← exec, ← observation]
  exact .next life read (.done _)

private theorem append {base : Word} {s u t : Cpu} {a b : List Event}
    (first : Fetched base s a u) (last : Fetched base u b t) : Fetched base s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch _ ih => exact .next live fetch (ih last)

private theorem sumAddr (base : Word) (i n : Nat) :
    address base i + BitVec.ofNat 64 n = address base (i+n) := by
  unfold address
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem addCarry (a b : Word) (f : Flags) :
    (Flags.add .q a b f).cf = decide ((a + b).toNat < a.toNat) := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega


private theorem addReg (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩ s =
      move (s.setFlags (Flags.add .q s.regs.r8 s.regs.rax s.flags)) .r8
        (s.regs.r8 + s.regs.rax) (s.rip + 3#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Value.trunc, Regs.get, Flags.addResult, Size.mask, allOnes]

private theorem cmpFinite (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩ s =
      compare s s.regs.r8 (-1) (s.rip + 4#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Regs.get,
    Size.mask, allOnes]

private theorem clampStep (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.imm (-2)), 7⟩ s = move s .r8 (-2) (s.rip + 7#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView, allOnes]

private def mathFrame (s : Cpu) :=
  (s.mem, s.ms, s.regs.rsp, s.regs.rax, Quic.PTOPeriodUncapped.X86_64.nonvolatile s,
    Quic.PTOPeriodUncapped.X86_64.ambient s)

private theorem addAndBranch (base : Word) (s : Cpu) (i : Nat)
    (route : i = 66 ∨ i = 71 ∨ i = 76) (pc : s.rip = address base i)
    (alive : s.ms = none) (image : memoryImage base s.mem = byteImage)
    (cap : canonical (address base 87) = true) :
    let a := s.regs.r8
    let b := s.regs.rax
    ∃ t, Fetched base s (additionTrace base i) t ∧
      t.rip = address base (if (a+b).toNat < b.toNat then 87 else i+5) ∧
      t.regs.r8 = a+b ∧ mathFrame t = mathFrame s := by
  intro a b
  let u := move (s.setFlags (Flags.add .q a b s.flags)) .r8 (a+b) (address base (i+3))
  let d : Int := Int.ofNat (82-i)
  let target := if (a+b).toNat < b.toNat then 87 else i+5
  let t := {u with rip := address base target}
  have hbound : i < 2^64 := by omega
  have hbound' : i+3 < 2^64 := by omega
  have add := fetched base i s u ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
    (plain base i) image alive pc
    (by rcases route with rfl | rfl | rfl <;> decide +kernel)
    hbound (by simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, plain, pc])
    (by rw [addReg _ alive, pc, sumAddr])
  have carryTest : Cc.eval .b u.flags = decide ((a+b).toNat < b.toNat) := by
    change (Flags.add .q a b s.flags).cf = _
    rw [addCarry]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, BitVec.toNat_add]
    have ha := a.isLt
    have hb := b.isLt
    omega
  have direct : address base (i+3) + 2#64 + (↑d : Word) = address base 87 := by
    rcases route with rfl | rfl | rfl
    · exact (congrArg (· + 16#64) (sumAddr base 69 2)).trans (sumAddr base 71 16)
    · exact (congrArg (· + 11#64) (sumAddr base 74 2)).trans (sumAddr base 76 11)
    · exact (congrArg (· + 6#64) (sumAddr base 79 2)).trans (sumAddr base 81 6)
  have branch := fetched base (i+3) u t ⟨.jcc .b d, 2⟩ (plain base (i+3))
    image alive rfl (by rcases route with rfl | rfl | rfl <;> decide +kernel) hbound' rfl
    (by
      by_cases h : (a+b).toNat < b.toNat
      · have yes : Cc.eval .b u.flags = true := by simp only [carryTest, h, decide_true]
        have safe : canonical (u.rip + 2#64 + (↑d : Word)) = true := by
          change canonical (address base (i+3) + 2#64 + (↑d : Word)) = true
          rwa [direct]
        refine (jumpTake u .b d alive yes safe).trans ?_
        have pcEq : address base (i+3) + 2#64 + (↑d : Word) = address base target :=
          direct.trans (congrArg (address base) ((if_pos h).symm))
        exact congrArg (fun atPc => {u with rip := atPc}) pcEq
      · have no : Cc.eval .b u.flags = false := by simp only [carryTest, h, decide_false]
        refine (jumpSkip u .b d alive no).trans ?_
        have pcEq : address base (i+3) + 2#64 = address base target :=
          (sumAddr base (i+3) 2).trans (congrArg (address base) ((if_neg h).symm))
        exact congrArg (fun atPc => {u with rip := atPc}) pcEq)
  exact ⟨t, append add branch, rfl, rfl, rfl⟩

private theorem capDeadline (base : Word) (s : Cpu) (pc : s.rip = address base 87)
    (alive : s.ms = none) (image : memoryImage base s.mem = byteImage) :
    ∃ t, Fetched base s [plain base 87] t ∧ t.rip = address base 94 ∧
      t.regs.r8 = (-2 : Word) ∧ mathFrame t = mathFrame s := by
  let t := move s .r8 (-2) (address base 94)
  refine ⟨t, fetched base 87 s t ⟨.mov .q (.reg .r8) (.imm (-2)), 7⟩
    (plain base 87) image alive pc (by decide) (by decide) ?_ ?_, rfl, rfl, rfl⟩
  · simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, plain, pc]
  · rw [clampStep _ alive, pc, sumAddr]

private theorem finishDeadline (base : Word) (s : Cpu) (pc : s.rip = address base 81)
    (alive : s.ms = none) (image : memoryImage base s.mem = byteImage)
    (target : canonical (address base 94) = true) :
    ∃ t, Fetched base s ([plain base 81, plain base 85] ++
        (if s.regs.r8 = -1 then [plain base 87] else [])) t ∧ t.rip = address base 94 ∧
      t.regs.r8 = (if s.regs.r8 = -1 then -2 else s.regs.r8) ∧ mathFrame t = mathFrame s := by
  let u := compare s s.regs.r8 (-1) (address base 85)
  have test := fetched base 81 s u ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩
    (plain base 81) image alive pc (by decide) (by decide)
    (by simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, plain, pc])
    (by rw [cmpFinite _ alive, pc, sumAddr])
  have cond : Cc.eval .ne u.flags = !(s.regs.r8 == (-1 : Word)) :=
    congrArg Bool.not (zero s.regs.r8 (-1) s.flags)
  by_cases h : s.regs.r8 = -1
  · let v := {u with rip := address base 87}
    have no : Cc.eval .ne u.flags = false := by simp only [cond, h, beq_self_eq_true, Bool.not_true]
    have branch := fetched base 85 u v ⟨.jcc .ne 7, 2⟩ (plain base 85)
      image alive rfl (by decide) (by decide) rfl
      ((jumpSkip u .ne 7 alive no).trans (congrArg (fun z => {u with rip := z}) (sumAddr base 85 2)))
    obtain ⟨t, cap, ip, out, keep⟩ := capDeadline base v rfl alive image
    exact ⟨t, by simpa only [if_pos h] using append test (append branch cap), ip,
      by simpa only [if_pos h] using out, keep⟩
  · let v := {u with rip := address base 94}
    have yes : Cc.eval .ne u.flags = true := by
      have unequal : (s.regs.r8 == (-1 : Word)) = false := beq_eq_false_iff_ne.mpr h
      rw [cond, unequal]
      rfl
    have safe : canonical (u.rip + 2#64 + 7#64) = true := by
      change canonical (address base 85 + 2#64 + 7#64) = true
      rw [sumAddr, sumAddr]
      exact target
    have branch := fetched base 85 u v ⟨.jcc .ne 7, 2⟩ (plain base 85)
      image alive rfl (by decide) (by decide) rfl
      ((jumpTake u .ne 7 alive yes safe).trans (congrArg (fun z => {u with rip := z})
        ((congrArg (· + 7#64) (sumAddr base 85 2)).trans (sumAddr base 87 7))))
    exact ⟨v, by simpa only [if_neg h] using append test branch, rfl, by rw [if_neg h]; rfl, rfl⟩

private theorem mathFacts {s t : Cpu} (h : mathFrame s = mathFrame t) :
    s.mem = t.mem ∧ s.ms = t.ms ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rax = t.regs.rax ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile s = Quic.PTOPeriodUncapped.X86_64.nonvolatile t ∧
      Quic.PTOPeriodUncapped.X86_64.ambient s = Quic.PTOPeriodUncapped.X86_64.ambient t :=
  ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2.1) h, congrArg (·.2.2.2.1) h,
    congrArg (·.2.2.2.2.1) h, congrArg (·.2.2.2.2.2) h⟩

private theorem addDeadline (base : Word) (s : Cpu) (pc : s.rip = address base 66)
    (alive : s.ms = none) (image : memoryImage base s.mem = byteImage)
    (cap : canonical (address base 87) = true) (target : canonical (address base 94) = true) :
    ∃ t, Fetched base s (deadlineTrace base s.regs.r8 (some s.regs.rax)) t ∧
      t.rip = address base 94 ∧ t.regs.r8 = checkedDeadline s.regs.r8 (some s.regs.rax) ∧
      mathFrame t = mathFrame s := by
  obtain ⟨a, aRun, aPc, aSum, aKeep⟩ := addAndBranch base s 66 (by simp) pc alive image cap
  obtain ⟨aMem, aLive, _, aP, _, _⟩ := mathFacts aKeep
  have aImage : memoryImage base a.mem = byteImage := (congrArg (memoryImage base) aMem).trans image
  have aAlive := aLive.trans alive
  by_cases aOverflow : (s.regs.r8 + s.regs.rax).toNat < s.regs.rax.toNat
  · obtain ⟨t, run, ip, out, keep⟩ := capDeadline base a
      (by simpa only [if_pos aOverflow] using aPc) aAlive aImage
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_pos aOverflow] using append aRun run,
      ip, by simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_pos aOverflow,
        Option.bind_none] using out, keep.trans aKeep⟩
  have aNext : a.rip = address base 71 := by simpa only [if_neg aOverflow] using aPc
  obtain ⟨b, bRun, bPc, bSum, bKeep⟩ := addAndBranch base a 71 (by simp) aNext aAlive aImage cap
  obtain ⟨bMem, bLive, _, bP, _, _⟩ := mathFacts bKeep
  have bImage : memoryImage base b.mem = byteImage := (congrArg (memoryImage base) bMem).trans aImage
  have bAlive := bLive.trans aAlive
  rw [aSum, aP] at bPc bSum
  by_cases bOverflow : (s.regs.r8 + s.regs.rax + s.regs.rax).toNat < s.regs.rax.toNat
  · obtain ⟨t, run, ip, out, keep⟩ := capDeadline base b
      (by simpa only [if_pos bOverflow] using bPc) bAlive bImage
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg aOverflow, if_pos bOverflow, List.append_assoc]
        using append aRun (append bRun run),
      ip, by simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg aOverflow, if_pos bOverflow,
        Option.bind_none] using out, keep.trans (bKeep.trans aKeep)⟩
  have bNext : b.rip = address base 76 := by simpa only [if_neg bOverflow] using bPc
  obtain ⟨c, cRun, cPc, cSum, cKeep⟩ := addAndBranch base b 76 (by simp) bNext bAlive bImage cap
  obtain ⟨cMem, cLive, _, _, _, _⟩ := mathFacts cKeep
  have cImage : memoryImage base c.mem = byteImage := (congrArg (memoryImage base) cMem).trans bImage
  have cAlive := cLive.trans bAlive
  rw [bSum, bP, aP] at cPc cSum
  by_cases cOverflow : (s.regs.r8 + s.regs.rax + s.regs.rax + s.regs.rax).toNat < s.regs.rax.toNat
  · obtain ⟨t, run, ip, out, keep⟩ := capDeadline base c
      (by simpa only [if_pos cOverflow] using cPc) cAlive cImage
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg aOverflow, if_neg bOverflow, if_pos cOverflow,
        List.append_assoc] using append aRun (append bRun (append cRun run)),
      ip, by simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg aOverflow, if_neg bOverflow,
        if_pos cOverflow, Option.bind_none] using out, keep.trans (cKeep.trans (bKeep.trans aKeep))⟩
  have cNext : c.rip = address base 81 := by simpa only [if_neg cOverflow] using cPc
  obtain ⟨t, run, ip, out, keep⟩ := finishDeadline base c cNext cAlive cImage target
  rw [cSum] at run out
  exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg aOverflow, if_neg bOverflow, if_neg cOverflow,
      List.append_assoc] using append aRun (append bRun (append cRun run)),
    ip, by simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg aOverflow, if_neg bOverflow,
      if_neg cOverflow] using out, keep.trans (cKeep.trans (bKeep.trans aKeep))⟩

private theorem imageAfterStore (base : Word) (m : Mem) (loc value : Word)
    (image : memoryImage base m = byteImage) (sep : apart base byteImage.length loc 8) :
    memoryImage base (m.writeSize .q loc value) = byteImage := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeN_outside m loc _ value 8 (sep i (List.mem_range.mp hi)))

private theorem resumedImage (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    memoryImage base (throughCallMemory base s) = byteImage := by
  have img : memoryImage base (preparedMemory base s) = byteImage := by
    rw [← e.image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (foldRead (prefixStores base s) base byteImage.length s.mem
      (storesApart base s _ _ e.codeStack e.codeConn) i (List.mem_range.mp hi))
  have sep : apart base byteImage.length (stackBase s + 32) 8 := by
    simpa only [BitVec.add_zero] using subApart e.codeStack (i := 0) (j := 32)
      (m := byteImage.length) (n := 8) (by omega) (by decide)
  unfold throughCallMemory
  cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 with
  | none => exact img
  | some p => exact imageAfterStore base (preparedMemory base s) _ p img sep

private theorem resumedClock (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    (throughCallMemory base s).readSize .q s.regs.rsi = snapshot s := by
  have img : (preparedMemory base s).readSize .q s.regs.rsi = snapshot s := by
    apply read_word_unchanged
    exact foldRead (prefixStores base s) s.regs.rsi 8 s.mem
      (storesApart base s _ _ e.clockStack (apartSymm e.connClock))
  have sep : apart s.regs.rsi 8 (stackBase s + 32) 8 := by
    simpa only [BitVec.add_zero] using subApart e.clockStack (i := 0) (j := 32)
      (m := 8) (n := 8) (by decide) (by decide)
  unfold throughCallMemory
  cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 with
  | none => exact img
  | some p => exact (stableWord (preparedMemory base s) _ _ p sep).trans img

private theorem resumedStack (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x)
    (n : Nat) (slot : n = 8 ∨ n = 16) :
    (throughCallMemory base s).readSize .q (stackBase s + BitVec.ofNat 64 n) =
      if n = 8 then s.regs.rdi else s.regs.rsi := by
  let f := stackBase s
  let a := f + BitVec.ofNat 64 n
  let conn := s.regs.rdi + Quic.PTOPeriodUncapped.countOffset
  let saveConn := s.mem.writeSize .q (f + 8) s.regs.rdi
  let saveClock := saveConn.writeSize .q (f + 16) s.regs.rsi
  let saveSpace := saveClock.writeSize .q (f + 24) 2
  let reset := saveSpace.writeSize .q conn 0
  have connSep : apart a 8 conn 8 :=
    subApart (apartSymm e.connStack) (i := n) (j := 2296) (m := 8) (n := 8)
      (by omega) (by decide)
  have linkSep : apart a 8 f 8 := by
    have h := apartSymm (separateOffset f (i := 0) (j := n) (m := 8) (n := 8) (by omega) (by omega))
    simpa only [BitVec.add_zero] using h
  have spaceSep : apart a 8 (f + 24) 8 := separateOffset f (i := n) (j := 24) (by omega) (by decide)
  have outSep : apart a 8 (f + 32) 8 := separateOffset f (i := n) (j := 32) (by omega) (by decide)
  have prepared : (preparedMemory base s).readSize .q a = saveClock.readSize .q a :=
    (stableWord reset a f (continuation base) linkSep).trans
      ((stableWord saveSpace a conn 0 connSep).trans (stableWord saveClock a (f + 24) 2 spaceSep))
  have value : saveClock.readSize .q a = if n = 8 then s.regs.rdi else s.regs.rsi := by
    rcases slot with rfl | rfl
    · exact (stableWord saveConn (f + 8) (f + 16) s.regs.rsi
        (separateOffset f (i := 8) (j := 16) (by decide) (by decide))).trans
          (read_write_word s.mem (f + 8) s.regs.rdi)
    · exact read_write_word saveConn (f + 16) s.regs.rsi
  unfold throughCallMemory
  cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 with
  | none => exact prepared.trans value
  | some p => exact (stableWord (preparedMemory base s) a (f + 32) p outSep).trans (prepared.trans value)

private theorem resumedPeriod (base : Word) (s : Cpu) (p : Word) (h : postPeriod s = some p) :
    (throughCallMemory base s).readSize .q (stackBase s + 32) = p := by
  rw [show throughCallMemory base s = (preparedMemory base s).writeSize .q (stackBase s + 32) p from by
    unfold throughCallMemory
    rw [show (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 = some p from h]]
  exact read_write_word (preparedMemory base s) (stackBase s + 32) p

private def ioFrame (s : Cpu) :=
  (s.mem, s.ms, s.regs.rsp, Quic.PTOPeriodUncapped.X86_64.nonvolatile s, Quic.PTOPeriodUncapped.X86_64.ambient s)

private theorem ioFacts {s t : Cpu} (h : ioFrame s = ioFrame t) :
    s.mem = t.mem ∧ s.ms = t.ms ∧ s.regs.rsp = t.regs.rsp ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile s = Quic.PTOPeriodUncapped.X86_64.nonvolatile t ∧
      Quic.PTOPeriodUncapped.X86_64.ambient s = Quic.PTOPeriodUncapped.X86_64.ambient t :=
  ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2.1) h,
    congrArg (·.2.2.2.1) h, congrArg (·.2.2.2.2) h⟩

private theorem mathIO {s t : Cpu} (h : mathFrame s = mathFrame t) : ioFrame s = ioFrame t :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.2)) h

private theorem testStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s =
      (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Regs.get, Value.trunc,
    Size.mask, allOnes]

private theorem statusBranch (base : Word) (s : Cpu)
    (pc : s.rip = address base 48) (alive : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (target : canonical (address base 87) = true) :
    ∃ u, Fetched base s [plain base 48, plain base 51] u ∧
      u.rip = address base (if s.regs.rax = 0 then 53 else 87) ∧ mathFrame u = mathFrame s := by
  let t := (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (address base 51)
  let u := {t with rip := address base (if s.regs.rax = 0 then 53 else 87)}
  have step1 := fetched base 48 s t ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (plain base 48) image alive pc (by decide) (by decide)
    (by simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, plain, pc])
    (by rw [testStatus s alive, pc, sumAddr])
  have cond : Cc.eval .ne t.flags = !(s.regs.rax == 0) := by
    simp [t, Cpu.setRip, Cpu.setFlags, Cc.eval, Flags.logic, Flags.fromResult,
      Value.isZero, Value.trunc, Size.mask, allOnes]
  have step2 := fetched base 51 t u ⟨.jcc .ne 34, 2⟩ (plain base 51)
    image alive rfl (by decide) (by decide) rfl (by
      by_cases h : s.regs.rax = 0
      · have no : Cc.eval .ne t.flags = false := by simp only [cond, h, beq_self_eq_true, Bool.not_true]
        refine (jumpSkip t .ne 34 alive no).trans ?_
        exact congrArg (fun z => {t with rip := z})
          ((sumAddr base 51 2).trans (congrArg (address base) ((if_pos h).symm)))
      · have yes : Cc.eval .ne t.flags = true := by
          have hr : (s.regs.rax == 0) = false := beq_eq_false_iff_ne.mpr h
          rw [cond, hr]
          rfl
        have jump : t.rip + 2#64 + 34#64 = address base 87 :=
          (congrArg (· + 34#64) (sumAddr base 51 2)).trans (sumAddr base 53 34)
        have safe : canonical (t.rip + 2#64 + 34#64) = true := by rwa [jump]
        refine (jumpTake t .ne 34 alive yes safe).trans ?_
        exact congrArg (fun z => {t with rip := z}) (jump.trans (congrArg (address base) ((if_neg h).symm))))
  exact ⟨u, append step1 step2, rfl, rfl⟩

private theorem loadAt (base : Word) (s : Cpu) (off n : Nat) (dest ptr : GPR) (disp : Int)
    (a v : Word) (pc : s.rip = address base off) (alive : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (bound : off < 2^64)
    (addrEq : s.regs.get ptr + (↑disp : Word) = a) (readEq : s.mem.readSize .q a = v)
    (decodeEq : decode (byteImage.drop off) =
      some ⟨.mov .q (.reg dest) (.mem {base := some ptr, disp := disp}), n⟩) :
    Fetched base s [(address base off, some (a, 8), none)] (move s dest v (address base (off+n))) := by
  apply fetched base off s _ ⟨.mov .q (.reg dest) (.mem {base := some ptr, disp := disp}), n⟩
    _ image alive pc decodeEq bound
  · have ea : s.regs.get ptr + 0#64 + (↑disp : Word) = a :=
      (congrArg (· + (↑disp : Word)) (BitVec.add_zero _)).trans addrEq
    change (s.rip, some (s.regs.get ptr + 0#64 + (↑disp : Word), 8), none) = _
    rw [pc, ea]
  · rw [loadWord s dest ptr disp n alive, addrEq, readEq, pc, sumAddr]

private theorem readClock (base : Word) (entry s : Cpu) (r w x : Word → Prop) (e : Entry base entry r w x)
    (p : Word) (period : postPeriod entry = some p)
    (pc : s.rip = address base 53) (alive : s.ms = none) (sp : s.regs.rsp = stackBase entry + 8)
    (mem : s.mem = throughCallMemory base entry) :
    ∃ t, Fetched base s (readClockTrace base entry) t ∧ t.rip = address base 66 ∧
      t.regs.r8 = snapshot entry ∧ t.regs.rax = p ∧ ioFrame t = ioFrame s := by
  let f := stackBase entry
  let a := move s .rax p (address base 58)
  let b := move a .rcx entry.regs.rsi (address base 63)
  let t := move b .r8 (snapshot entry) (address base 66)
  have image : memoryImage base s.mem = byteImage := (congrArg (memoryImage base) mem).trans (resumedImage base entry r w x e)
  have pto : s.mem.readSize .q (f + 32) = p := (congrArg (·.readSize .q (f + 32)) mem).trans (resumedPeriod base entry p period)
  have clockSpill : s.mem.readSize .q (f + 16) = entry.regs.rsi :=
    (congrArg (·.readSize .q (f + 16)) mem).trans (resumedStack base entry r w x e 16 (Or.inr rfl))
  have clock : s.mem.readSize .q entry.regs.rsi = snapshot entry :=
    (congrArg (·.readSize .q entry.regs.rsi) mem).trans (resumedClock base entry r w x e)
  have f1 : s.regs.get .rsp + (↑(24 : Int) : Word) = f + 32 := by
    change s.regs.rsp + 24#64 = f + 32
    rw [sp]
    exact (BitVec.add_assoc f 8#64 24#64)
  have f2 : a.regs.get .rsp + (↑(8 : Int) : Word) = f + 16 := by
    change s.regs.rsp + 8#64 = f + 16
    rw [sp]
    exact (BitVec.add_assoc f 8#64 8#64)
  have f3 : b.regs.get .rcx + (↑(0 : Int) : Word) = entry.regs.rsi := BitVec.add_zero _
  have h1 := loadAt base s 53 5 .rax .rsp 24 (f+32) p pc alive image (by decide) f1 pto (by decide)
  have h2 := loadAt base a 58 5 .rcx .rsp 8 (f+16) entry.regs.rsi rfl alive image (by decide) f2 clockSpill (by decide)
  have h3 := loadAt base b 63 3 .r8 .rcx 0 entry.regs.rsi (snapshot entry)
    rfl alive image (by decide) f3 clock (by decide)
  exact ⟨t, append h1 (append h2 h3), rfl, rfl, rfl, rfl⟩

private theorem ptoStatus (s : Cpu) :
    (Quic.PTOPeriodUncapped.result (ptoInputs s)).1 = if (postPeriod s).isSome then 0 else 2 := by
  have general (ok : Prop) [Decidable ok] (p : Word) :
      (if ok then (0#64, some p) else (2#64, none)).1 =
        if (if ok then (0#64, some p) else (2#64, none)).2.isSome then 0 else 2 := by
    by_cases h : ok <;> simp [h]
  exact general _ _

private theorem runDeadline (base : Word) (entry s : Cpu) (r w x : Word → Prop)
    (e : Entry base entry r w x) (pc : s.rip = continuation base) (alive : s.ms = none)
    (sp : s.regs.rsp = stackBase entry + 8) (mem : s.mem = throughCallMemory base entry)
    (status : s.regs.rax = (Quic.PTOPeriodUncapped.result (ptoInputs entry)).1) :
    ∃ t, Fetched base s ([plain base 48, plain base 51] ++
      (match postPeriod entry with | none => [] | some _ => readClockTrace base entry) ++
      deadlineTrace base (snapshot entry) (postPeriod entry)) t ∧
      t.rip = address base 94 ∧ t.regs.r8 = checkedDeadline (snapshot entry) (postPeriod entry) ∧
      ioFrame t = ioFrame s := by
  have image : memoryImage base s.mem = byteImage :=
    (congrArg (memoryImage base) mem).trans (resumedImage base entry r w x e)
  have cap := e.codeCanonical 87 (by decide)
  have target := e.codeCanonical 94 (by decide)
  obtain ⟨tested, front, next, testKeep⟩ := statusBranch base s pc alive image cap
  obtain ⟨testMem, testLive, testSp, _, _, _⟩ := mathFacts testKeep
  have testImage : memoryImage base tested.mem = byteImage := (congrArg (memoryImage base) testMem).trans image
  cases result : postPeriod entry with
  | none =>
    have notZero : s.regs.rax ≠ 0 := by rw [status, ptoStatus, result]; decide
    have path : tested.rip = address base 87 := by simpa only [if_neg notZero] using next
    obtain ⟨t, tail, ip, value, keep⟩ := capDeadline base tested path (testLive.trans alive) testImage
    exact ⟨t, append front tail, ip, value, mathIO (keep.trans testKeep)⟩
  | some p =>
    have ok : s.regs.rax = 0 := by rw [status, ptoStatus, result]; rfl
    have path : tested.rip = address base 53 := by simpa only [if_pos ok] using next
    obtain ⟨clocked, loads, mathPc, now, pto, loadKeep⟩ := readClock base entry tested r w x e p result
      path (testLive.trans alive) (testSp.trans sp) (testMem.trans mem)
    obtain ⟨loadMem, loadLive, _, _, _⟩ := ioFacts loadKeep
    have loadImage : memoryImage base clocked.mem = byteImage := (congrArg (memoryImage base) loadMem).trans testImage
    obtain ⟨t, tail, ip, value, keep⟩ := addDeadline base clocked mathPc (loadLive.trans (testLive.trans alive))
      loadImage cap target
    rw [now, pto] at tail value
    exact ⟨t, by simpa only [List.append_assoc] using append front (append loads tail), ip, value,
      (mathIO keep).trans (loadKeep.trans (mathIO testKeep))⟩

private theorem callerReturn (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    (throughCallMemory base s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  let f := stackBase s
  have stackAddr : s.regs.rsp = f + 48 := by unfold f stackBase; bv_omega
  have sep (n : Nat) (h : n + 8 ≤ 48) : apart s.regs.rsp 8 (f + BitVec.ofNat 64 n) 8 := by
    rw [stackAddr]
    exact apartSymm (separateOffset f (i := n) (j := 48) h (by decide))
  have connSep (n : Nat) (h : n + 8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
      apart s.regs.rsp 8 (s.regs.rdi + BitVec.ofNat 64 n) 8 := by
    rw [stackAddr]
    exact subApart (apartSymm e.connStack) (i := 48) (j := n) (m := 8) (n := 8) (by decide) h
  have stores : ∀ p ∈ prefixStores base s, apart s.regs.rsp 8 p.1 8 := by
    intro p hp
    simp [prefixStores] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact sep 8 (by decide)
    · exact sep 16 (by decide)
    · exact sep 24 (by decide)
    · exact connSep 2296 (by decide)
    · simpa only [BitVec.add_zero] using sep 0 (by decide)
  have prep : (preparedMemory base s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    read_word_unchanged s.regs.rsp (foldRead (prefixStores base s) s.regs.rsp 8 s.mem stores)
  unfold throughCallMemory
  cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 with
  | none => exact prep
  | some p => exact (stableWord (preparedMemory base s) _ _ p (sep 32 (by decide))).trans prep

private def store (s : Cpu) (loc value pc : Word) : Cpu :=
  {s with mem := s.mem.writeSize .q loc value, rip := pc}

private theorem storeAt (base : Word) (s : Cpu) (off n : Nat) (src : Operand) (reg : GPR) (disp : Int)
    (loc v : Word) (pc : s.rip = address base off) (alive : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (bound : off < 2^64)
    (addressEq : s.regs.get reg + (↑disp : Word) = loc)
    (source : src = .imm v ∨ ∃ g, src = .reg g ∧ v = s.regs.get g)
    (decoded : decode (byteImage.drop off) =
      some ⟨.mov .q (.mem {base := some reg, disp := disp}) src, n⟩) :
    Fetched base s [(address base off, none, some (loc, 8))]
      (store s loc v (address base (off+n))) := by
  apply fetched base off s _ ⟨.mov .q (.mem {base := some reg, disp := disp}) src, n⟩
    _ image alive pc decoded bound
  · rcases source with rfl | ⟨g, rfl, hv⟩ <;>
      change (s.rip, none, some (s.regs.get reg + 0#64 + (↑disp : Word), 8)) = _ <;>
      rw [pc, BitVec.add_zero, addressEq]
  · refine (storeStep s src v reg disp n alive source).trans ?_
    rw [addressEq, pc, sumAddr]
    rfl

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      move (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) .rax 0 (s.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, move,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask]

private theorem addStack (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s =
      move (s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)) .rsp
        (s.regs.rsp + 40) (s.rip + 4#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Value.trunc, Regs.get, Flags.addResult, Size.mask, allOnes]

private theorem finishTimer (base : Word) (entry s : Cpu) (r w x : Word → Prop) (e : Entry base entry r w x)
    (pc : s.rip = address base 94) (alive : s.ms = none) (sp : s.regs.rsp = stackBase entry + 8)
    (mem : s.mem = throughCallMemory base entry)
    (deadline : s.regs.r8 = checkedDeadline (snapshot entry) (postPeriod entry)) :
    ∃ final, Fetched base s (storesTrace base entry) final ∧
      final.rip = entry.mem.readSize .q entry.regs.rsp ∧ final.regs.rsp = entry.regs.rsp + 8 ∧
      final.ms = none ∧ final.regs.rax = 0 ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile final = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
      Quic.PTOPeriodUncapped.X86_64.ambient final = Quic.PTOPeriodUncapped.X86_64.ambient s ∧
      final.mem = finalMemory base entry := by
  let f := stackBase entry
  let conn := entry.regs.rdi
  let a := move s .rdi conn (address base 98)
  let b := store a (conn + closeOffset) s.regs.r8 (address base 105)
  let c := store b (conn + lossOffset) (-1) (address base 116)
  let d := store c (conn + pingOffset) (-1) (address base 127)
  let g := move (d.undefBit.2.setFlags (Flags.logic .d 0 d.undefBit.1 d.flags)) .rax 0 (address base 129)
  let h := move (g.setFlags (Flags.add .q g.regs.rsp 40 g.flags)) .rsp entry.regs.rsp (address base 133)
  let final := {h with regs := {h.regs with rsp := entry.regs.rsp + 8}, rip := entry.mem.readSize .q entry.regs.rsp}
  have image : memoryImage base s.mem = byteImage :=
    (congrArg (memoryImage base) mem).trans (resumedImage base entry r w x e)
  have imageSep (off : Nat) (bound : off + 8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
      apart base byteImage.length (conn + BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using subApart e.codeConn (i := 0) (j := off) (m := byteImage.length)
      (n := 8) (by omega) bound
  have bImg : memoryImage base b.mem = byteImage := imageAfterStore base s.mem _ _ image (imageSep 2336 (by decide))
  have cImg : memoryImage base c.mem = byteImage := imageAfterStore base b.mem _ _ bImg (imageSep 2304 (by decide))
  have dImg : memoryImage base d.mem = byteImage := imageAfterStore base c.mem _ _ cImg (imageSep 2344 (by decide))
  have savedConn : s.mem.readSize .q (f + 8) = conn :=
    (congrArg (·.readSize .q (f + 8)) mem).trans (resumedStack base entry r w x e 8 (Or.inl rfl))
  have stackLoad : s.regs.get .rsp + (↑(0 : Int) : Word) = f + 8 := (BitVec.add_zero _).trans sp
  have stackRestore : g.regs.rsp + 40 = entry.regs.rsp := by
    change s.regs.rsp + 40 = entry.regs.rsp
    rw [sp]
    unfold stackBase
    bv_omega
  have returnSep (off : Nat) (bound : off + 8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
      apart entry.regs.rsp 8 (conn + BitVec.ofNat 64 off) 8 := by
    have retSlot : entry.regs.rsp = f + 48 := by unfold f stackBase; bv_omega
    rw [retSlot]
    exact subApart (apartSymm e.connStack) (i := 48) (j := off) (m := 8) (n := 8) (by decide) bound
  have addrReturn : h.mem.readSize .q h.regs.rsp = entry.mem.readSize .q entry.regs.rsp := by
    have pin : s.mem.readSize .q entry.regs.rsp = entry.mem.readSize .q entry.regs.rsp :=
      (congrArg (·.readSize .q entry.regs.rsp) mem).trans (callerReturn base entry r w x e)
    exact (stableWord c.mem entry.regs.rsp (conn + pingOffset) (-1) (returnSep 2344 (by decide))).trans
      ((stableWord b.mem entry.regs.rsp (conn + lossOffset) (-1) (returnSep 2304 (by decide))).trans
        ((stableWord s.mem entry.regs.rsp (conn + closeOffset) s.regs.r8 (returnSep 2336 (by decide))).trans pin))
  have safeReturn : canonical (h.mem.readSize .q h.regs.rsp) = true := (congrArg canonical addrReturn).trans e.returnCanonical
  have sa := loadAt base s 94 4 .rdi .rsp 0 (f+8) conn pc alive image (by decide) stackLoad savedConn (by decide)
  have sb := storeAt base a 98 7 (.reg .r8) .rdi 2336 (conn+closeOffset) s.regs.r8
    rfl alive image (by decide) rfl (Or.inr ⟨.r8, rfl, rfl⟩) (by decide)
  have sc := storeAt base b 105 11 (.imm (-1)) .rdi 2304 (conn+lossOffset) (-1)
    rfl alive bImg (by decide) rfl (Or.inl rfl) (by decide)
  have sd := storeAt base c 116 11 (.imm (-1)) .rdi 2344 (conn+pingOffset) (-1)
    rfl alive cImg (by decide) rfl (Or.inl rfl) (by decide)
  have sg := fetched base 127 d g ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (plain base 127) dImg alive rfl (by decide) (by decide) rfl
    ((clearStatus d alive).trans (congrArg (move (d.undefBit.2.setFlags
      (Flags.logic .d 0 d.undefBit.1 d.flags)) .rax 0) (sumAddr base 127 2)))
  have restorePair : (g.regs.rsp + 40, g.rip + 4#64) = (entry.regs.rsp, address base 133) :=
    Prod.ext stackRestore (sumAddr base 129 4)
  have sh := fetched base 129 g h ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
    (plain base 129) dImg alive rfl (by decide) (by decide) rfl
    ((addStack g alive).trans (congrArg
      (fun p : Word × Word => move (g.setFlags (Flags.add .q g.regs.rsp 40 g.flags)) .rsp p.1 p.2)
      restorePair))
  have sf := fetched base 133 h final ⟨.ret, 1⟩
    (address base 133, some (entry.regs.rsp, 8), none) dImg alive rfl (by decide) (by decide) rfl
    ((ret h alive safeReturn).trans (congrArg (fun p => {h with
      regs := {h.regs with rsp := entry.regs.rsp + 8}
      rip := p}) addrReturn))
  have pair : (s.mem, s.regs.r8) =
      (throughCallMemory base entry, checkedDeadline (snapshot entry) (postPeriod entry)) :=
    Prod.ext mem deadline
  let update := fun p : Mem × Word => (((p.1.writeSize .q (conn + closeOffset) p.2).writeSize .q
    (conn + lossOffset) (-1)).writeSize .q (conn + pingOffset) (-1))
  have memFinal : final.mem = finalMemory base entry := by
    change update (s.mem, s.regs.r8) = update (throughCallMemory base entry,
      checkedDeadline (snapshot entry) (postPeriod entry))
    exact congrArg update pair
  exact ⟨final, append sa (append sb (append sc (append sd (append sg (append sh sf))))),
    rfl, rfl, alive, rfl, rfl, rfl, memFinal⟩


private theorem suffixLength (base : Word) (entry : Cpu) : (suffixTrace base entry).length ≤ 21 := by
  unfold suffixTrace deadlineTrace
  cases postPeriod entry with
  | none => exact (by decide : 10 ≤ 21)
  | some p =>
    cases ha : checkedAdd (snapshot entry) p with
    | none => simp only [ha]; exact (by decide : 15 ≤ 21)
    | some a =>
      cases hb : checkedAdd a p with
      | none => simp only [ha, hb]; exact (by decide : 17 ≤ 21)
      | some b =>
        cases hc : checkedAdd b p with
        | none => simp only [ha, hb, hc]; exact (by decide : 19 ≤ 21)
        | some c =>
          simp only [ha, hb, hc]
          by_cases h : c = -1
          · rw [if_pos h]
            exact (by decide : 21 ≤ 21)
          · rw [if_neg h]
            exact (by decide : 20 ≤ 21)

theorem suffix_equal : SuffixExpected := by
  intro base entry resumed r w x valid pc sp live status memory
  obtain ⟨deadlineState, deadlineRun, deadlinePc, deadline, keep⟩ :=
    runDeadline base entry resumed r w x valid pc live sp memory status
  obtain ⟨m, alive, stack, saved, amb⟩ := ioFacts keep
  obtain ⟨final, storeRun, ip, top, liveFinal, statusFinal, nonvolatile, ambient, result⟩ :=
    finishTimer base entry deadlineState r w x valid deadlinePc (alive.trans live)
      (stack.trans sp) (m.trans memory) deadline
  exact ⟨final, append deadlineRun storeRun, ip, top, liveFinal, statusFinal, nonvolatile.trans saved,
    ambient.trans amb, result, suffixLength base entry⟩

#print axioms Quic.CloseTimer.X86_64.suffix_equal

end Quic.CloseTimer.X86_64
