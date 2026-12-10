import Requirements.QuicPNDecodeARM64
import Proofs.QuicPNDecodeReference

namespace Quic.PNDecode.ARM64

open Arm64

private def instruction (i : Fin words.length) : Instr :=
  (Arm64.decode words[i.val]).getD (.ret (.gpr 30))

private theorem decoded (i : Fin words.length) :
    Arm64.decode words[i.val] = some (instruction i) := by decide +revert +kernel

private def addr (base : Word64) (offset : Nat) := base + BitVec.ofNat 64 offset

private theorem fetchInstruction {base : Word64} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (addr base (4 * i.val)) = some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  simp only [addr, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
  rfl

private theorem replayOne (base : Word64) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base (4 * i.val))
    (ev : observe s (instruction i) = event)
    (exec : (program base).evalInst (instruction i) s = t) :
    Fetched (program base) s [event] t := by
  subst event
  subst t
  exact .next running (pc ▸ fetchInstruction loaded i) (.done _)

private theorem fetchedJoin {prog : Program} {s t u : State} {a b : List Event}
    (h : Fetched prog s a t) (h' : Fetched prog t b u) : Fetched prog s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private def put (base : Word64) (offset : Nat) (s : State) (r : BitVec 5) (v : Word64) : State :=
  (s.writeReg64 (.gpr r) v).setPC (addr base offset)

private def jump (base : Word64) (offset : Nat) (s : State) : State :=
  s.setPC (addr base offset)

private def flags (base : Word64) (offset : Nat) (s : State) (p : PState) : State :=
  (s.setPState p).setPC (addr base offset)

private def readAt (base : Word64) (off : Nat) (a : Word64) : Event :=
  (addr base off, some (a, 8), none)

private def atSite (base : Word64) (off : Nat) : Event :=
  (addr base off, none, none)

private theorem wordLoad (base : Word64) (s : State) (d b : BitVec 5)
    (allowed : s.mem.canRead (ptr s b) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) 0)) s =
      (s.writeReg64 (.gpr d) (wordAt s b)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr b)) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, ptr, wordAt]

private theorem advanceAt (base : Word64) (s : State) (off : Nat)
    (pc : s.pc = addr base off) : s.advancePC = jump base (off + 4) s := by
  simp only [State.advancePC, jump, State.setPC, pc, addr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem jumpBy (base : Word64) (s : State) (off to : Nat) (delta : Word64)
    (pc : s.pc = addr base off)
    (displacement : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 to) :
    s.setPC (s.pc + delta) = jump base to s := by
  simp only [jump, pc, addr, BitVec.add_assoc, displacement]

private theorem subResult (x y : Word64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private def widthMask (s : State) : Word64 := (wordAt s 1 - 8) &&& ~~~24

private def widthFlags (s : State) : PState :=
  { n := (widthMask s).msb, z := widthMask s == 0, c := false, v := false }

private def afterWidth (base : Word64) (s : State) : State :=
  let t1 := put base 4 s 1 (wordAt s 1)
  let t2 := put base 8 t1 4 (wordAt s 1 - 8)
  let t3 := flags base 12 t2 (widthFlags s)
  jump base (if widthMask s = 0 then 16 else 156) t3

private theorem replayWidth (base : Word64) (s : State) (e : Entry base s) :
    Fetched (program base) s
      [readAt base 0 (ptr s 1), atSite base 4, atSite base 8, atSite base 12] (afterWidth base s) := by
  let t1 := put base 4 s 1 (wordAt s 1)
  let t2 := put base 8 t1 4 (wordAt s 1 - 8)
  let t3 := flags base 12 t2 (widthFlags s)
  have h1 : Fetched (program base) s [readAt base 0 (ptr s 1)] t1 := by
    apply replayOne base s t1 ⟨0, by decide⟩ e.image e.running
    · simpa [addr] using e.pc
    · change (s.pc, some (ptr s 1 + 0, 8), none) = _
      simp [readAt, addr, e.pc]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
      rw [wordLoad base s 1 1 e.bitsReadable]
      simp [t1, put, State.advancePC, State.setPC, State.writeReg64, e.pc, addr]
  have h2 : Fetched (program base) t1 [atSite base 4] t2 := by
    apply replayOne base t1 t2 ⟨1, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 1) 8 false) t1 = _
      have sub := subResult (wordAt s 1#5) 8#64
      change (AddWithCarry64 (wordAt s 1#5) 18446744073709551607#64 true).1 = wordAt s 1#5 - 8#64 at sub
      simp [Program.evalInst, execInstWithSvc, evalAddSub, sub, t2, t1, put, State.advancePC,
        State.setPC, State.writeReg, State.readReg, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, addr, BitVec.add_assoc]
  have h3 : Fetched (program base) t2 [atSite base 8] t3 := by
    apply replayOne base t2 t3 ⟨2, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 4) 0xffffffffffffffe7) t2 = _
      simp [Program.evalInst, execInstWithSvc, evalLogical, t3, t2, flags, put, State.advancePC,
        State.setPC, State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPState,
        RegFile.read, RegFile.write, addr, BitVec.add_assoc, widthFlags, widthMask]
  have h4 : Fetched (program base) t3 [atSite base 12] (afterWidth base s) := by
    apply replayOne base t3 (afterWidth base s) ⟨3, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.bCond .NE 144) t3 = _
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds]
      change (if !(widthMask s == 0) then t3.setPC (t3.pc + 144) else t3.advancePC) = _
      by_cases h : widthMask s = 0
      · have b : (widthMask s == 0) = true := beq_iff_eq.mpr h
        simp only [afterWidth, h, if_true]
        exact advanceAt base t3 12 rfl
      · have b : (widthMask s == 0) = false := beq_eq_false_iff_ne.mpr h
        simp only [b, Bool.not_false, if_true, afterWidth, h, if_false]
        exact jumpBy base t3 12 156 144 rfl (by decide)
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 h4))

/-- The exact ARM64 path that rejects a malformed width returns without a store. -/
theorem rejectsInvalidWidth (base : Word64) (s : State) (e : Entry base s)
    (bad : (wordAt s 1 - 8) &&& ~~~24 ≠ 0) :
    ∃ t, Fetched (program base) s (invalidWidthTrace base s) t ∧
      t.mem = s.mem ∧ NormalReturn s t := by
  have h : widthMask s ≠ 0 := bad
  let pre := afterWidth base s
  let marked := put base 160 pre 0 2
  let t := marked.setPC (ptr s 30)
  have pc : pre.pc = addr base 156 := by
    change addr base (if widthMask s = 0 then 16 else 156) = addr base 156
    rw [if_neg h]
  have h5 : Fetched (program base) pre [atSite base 156] marked := by
    apply replayOne base pre marked ⟨39, by decide⟩ e.image e.running pc
    · change (pre.pc, none, none) = _
      rw [pc]
      rfl
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) pre = _
      change (pre.writeReg64 (.gpr 0) 2).advancePC = _
      exact advanceAt base (pre.writeReg64 (.gpr 0) 2) 156 pc
  have h6 : Fetched (program base) marked [atSite base 160] t := by
    apply replayOne base marked t ⟨40, by decide⟩ e.image e.running rfl
    · rfl
    · change marked.setPC (ptr marked 30) = t
      rfl
  have hfull := fetchedJoin (replayWidth base s e) (fetchedJoin h5 h6)
  have href : reference s = .invalidArgument := by
    rw [reference, ← wordDecode_correct, wordDecode, if_pos bad]
  refine ⟨t, ?_, rfl, ?_⟩
  · simpa [invalidWidthTrace, readAt, atSite, addr] using hfull
  · refine ⟨rfl, rfl, e.running, ?_, ?_, ?_⟩
    · rw [href]
      rfl
    · intro r hr
      have n0 : r ≠ 0#5 := by intro eq; subst r; contradiction
      have n1 : r ≠ 1#5 := by intro eq; subst r; contradiction
      have n4 : r ≠ 4#5 := by intro eq; subst r; contradiction
      simp [t, marked, pre, afterWidth, put, jump, flags, State.setPC, State.setPState,
        State.writeReg64, RegFile.read, RegFile.write, n0, n1, n4]
    · rfl

end Quic.PNDecode.ARM64
