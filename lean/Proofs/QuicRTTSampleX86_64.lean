import Std.Tactic.BVDecide
import Requirements.QuicRTTSampleX86_64
import Proofs.QuicRTTSampleReference

namespace Quic.RTTSample.X86_64

open X86

set_option linter.unusedSimpArgs false

set_option maxRecDepth 4096
theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem fetchedAt {base : Word} {s t u : Cpu} {trace : List TraceEvent} {i : Instr}
    (n : Nat) (image : memoryImage base s.mem = bytes) (running : s.ms = none)
    (pc : s.rip = relativeAddress base n) (decoded : decode (bytes.drop n) = some i)
    (next : step i s = t) (tail : Fetched base t trace u) :
    Fetched base s (observe s i :: trace) u := by
  apply Fetched.next running
  · have delta : ((relativeAddress base n) - base).toNat = n % 2^64 := by
      rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
      exact BitVec.toNat_ofNat _ _
    unfold fetch
    rw [image, pc, delta]
    by_cases h : n < 2^64
    · simpa [Nat.mod_eq_of_lt h] using decoded
    · have large : n ≥ bytes.length := by unfold bytes; simp at *; omega
      rw [List.drop_eq_nil_of_le large] at decoded
      contradiction
  · rw [next]
    exact tail

theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

theorem stableImage (base p value : Word) (m : Mem) (image : memoryImage base m = bytes)
    (apart : Apart base bytes.length p 8) : memoryImage base (m.writeSize .q p value) = bytes := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i bound j hj))

theorem zero (a b : BitVec 64) (f : Flags) :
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

theorem offsetApart (root other : Word) (offset : Nat) (bound : offset + 8 ≤ connectionSize)
    (apart : Apart root connectionSize other size) :
    Apart other size (root + BitVec.ofNat 64 offset) 8 := by
  intro i hi j hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact apart (offset + j) (by omega) i hi eq.symm

theorem fieldApart (root : BitVec 64) (a b : Nat)
    (ordered : a + 8 ≤ b ∨ b + 8 ≤ a) (boundA : a + 8 ≤ 0x9d8) (boundB : b + 8 ≤ 0x9d8) :
    Apart (root + BitVec.ofNat 64 a) 8 (root + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg (· - root) same
  dsimp only at eq
  rw [BitVec.add_comm root, BitVec.add_sub_cancel,
    BitVec.add_comm root, BitVec.add_sub_cancel] at eq
  have nat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at nat
  omega


private def move (s : Cpu) (r : GPR) (v pc : Word) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private def store (s : Cpu) (a v pc : Word) : Cpu :=
  {s with mem := s.mem.writeSize .q a v, rip := pc}

private theorem loadWord (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Word))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes]
  try (cases d <;> rfl)

private theorem storeWord (s : Cpu) (r : GPR) (disp : Int) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := disp}) (.reg r), 7⟩ s =
      store s (s.regs.rdi + (↑disp : Word)) (s.regs.get r) (s.rip + 7#64) := by
  simp [store, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]
  try rfl

private def compare (s : Cpu) (lhs rhs pc : Word) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

private theorem cmpSentinel (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 0x8f0}) (.imm (-1)), 8⟩ s =
      compare s (s.mem.readSize .q (conn s + firstOffset)) unset (s.rip + 8#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allOnes, conn, firstOffset, unset]

private theorem branchInit (s : Cpu) (live : s.ms = none) (isZero : s.flags.zf = true) :
    step ⟨.jcc .ne 39, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, isZero, Cpu.setRip]

private theorem jumpInit (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + 177#64) = true) :
    step ⟨.jmp (.rel 177), 5⟩ s = {s with rip := s.rip + 5#64 + 177#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, Ea.addr, target]

private def shifted (s : Cpu) (w pc : Word) : Cpu :=
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  { s with
    regs := {s.regs with rsi := w >>> (1 : Nat)}
    flags := Flags.shiftFlags .shr .q w (w >>> (1 : Nat)) 1 cf ofl af s.flags
    rip := pc }

private theorem shiftWord (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rsi) (.imm8 1), 3⟩ s = shifted s s.regs.rsi (s.rip + 3#64) := by
  simp [shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Regs.get,
    Flags.shiftCount, Value.trunc, Size.mask, Value.writeView, allOnes]

private def cleared (s : Cpu) (pc : Word) : Cpu :=
  let (af, s) := s.undefBit
  {s with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 af s.flags, rip := pc}

private theorem clearRax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = cleared s (s.rip + 2#64) := by
  simp [cleared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem relativeNext (base : Word) (off n : Nat) :
    relativeAddress base off + BitVec.ofNat 64 n = relativeAddress base (off+n) := by
  simp only [relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem zeroBase (base : Word) : relativeAddress base 0 = base := BitVec.add_zero _

private theorem fetchedOne {base : Word} {s t : Cpu} {i : Instr} {event : TraceEvent}
    (n : Nat) (image : memoryImage base s.mem = bytes) (running : s.ms = none)
    (pc : s.rip = relativeAddress base n) (decoded : decode (bytes.drop n) = some i)
    (next : step i s = t) (expected : observe s i = event) : Fetched base s [event] t := by
  rw [← expected]
  exact fetchedAt n image running pc decoded next (.done _)

private theorem fetchedJoin {base : Word} {s t u : Cpu} {a b : List TraceEvent}
    (h : Fetched base s a t) (h' : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private theorem inputApart (conn a off : Word) (room : off.toNat + 8 ≤ connectionSize)
    (separate : Apart conn connectionSize a n) : Apart a n (conn + off) 8 := by
  simpa only [BitVec.ofNat_toNat] using offsetApart conn a off.toNat room separate

private theorem preserveImage {base : Word} {s : Cpu} (e : Entry base s)
    (m : Mem) (off value : Word) (room : off.toNat + 8 ≤ connectionSize)
    (h : memoryImage base m = bytes) :
    memoryImage base (m.writeSize .q (conn s + off) value) = bytes :=
  stableImage _ _ _ _ h (inputApart _ _ _ room e.separateCode)

private theorem fieldApartWord (conn a b : Word)
    (ordered : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (boundA : a.toNat + 8 ≤ 0x9d8) (boundB : b.toNat + 8 ≤ 0x9d8) :
    Apart (conn + a) 8 (conn + b) 8 := by
  simpa only [BitVec.ofNat_toNat] using fieldApart conn a.toNat b.toNat ordered boundA boundB

private def pureAt (base : Word) (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
private def readAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, some (a, 8), none)
private def writeAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, none, some (a, 8))

private theorem compareInitZero (s : Cpu) (w : Word) (h : w = unset) :
    (Flags.sub .q w unset s.flags).zf = true := by
  rw [zero, h]
  decide

set_option maxHeartbeats 600000 in
theorem initializes (base : Word) (s : Cpu) (e : Entry base s) (init : (before s).first = unset) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 56 := by
  let sample := latest s
  let clock := now s
  let m2 := s.mem.writeSize .q (conn s + latestOffset) sample
  let m6 := m2.writeSize .q (conn s + firstOffset) clock
  let m7 := m6.writeSize .q (conn s + minimumOffset) sample
  let m8 := m7.writeSize .q (conn s + smoothedOffset) sample
  let m10 := m8.writeSize .q (conn s + varianceOffset) (sample >>> (1 : Nat))
  let q1 := move s .rsi sample (relativeAddress base 3)
  let q2 := {q1 with mem := m2, rip := relativeAddress base 10}
  let q3 := compare q2 (before s).first unset (relativeAddress base 18)
  let q4 := {q3 with rip := relativeAddress base 20}
  let q5 := move q4 .rax clock (relativeAddress base 23)
  let q6 := {q5 with mem := m6, rip := relativeAddress base 30}
  let q7 := {q6 with mem := m7, rip := relativeAddress base 37}
  let q8 := {q7 with mem := m8, rip := relativeAddress base 44}
  let q9 := shifted q8 sample (relativeAddress base 47)
  let q10 := {q9 with mem := m10, rip := relativeAddress base 54}
  let q11 := {q10 with rip := relativeAddress base 236}
  let q12 := cleared q11 (relativeAddress base 238)
  let q13 := {q12 with regs := {q12.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have im2 := preserveImage e s.mem latestOffset sample (by decide) e.image
  have im6 := preserveImage e m2 firstOffset clock (by decide) im2
  have im7 := preserveImage e m6 minimumOffset sample (by decide) im6
  have im8 := preserveImage e m7 smoothedOffset sample (by decide) im7
  have im10 := preserveImage e m8 varianceOffset (sample >>> (1 : Nat)) (by decide) im8
  have firstRead : m2.readSize .q (conn s + firstOffset) = (before s).first :=
    output_preserves_return s.mem _ _ _
      (fun i j hi hj => fieldApartWord (conn s) firstOffset latestOffset (by decide) (by decide) (by decide) i hi j hj)
  have nowRead : m2.readSize .q (nowPtr s) = clock :=
    output_preserves_return s.mem _ _ _ (fun i j hi hj => inputApart _ _ latestOffset (by decide) e.separateNow i hi j hj)
  have returnRead : m10.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    have stable (m : Mem) (off value : Word) (room : off.toNat + 8 ≤ connectionSize) :
        (m.writeSize .q (conn s + off) value).readSize .q s.regs.rsp = m.readSize .q s.regs.rsp :=
      output_preserves_return m _ _ _ (fun i j hi hj => inputApart _ _ off room e.separateRet i hi j hj)
    exact (stable m8 varianceOffset (sample >>> (1 : Nat)) (by decide)).trans
      ((stable m7 smoothedOffset sample (by decide)).trans ((stable m6 minimumOffset sample (by decide)).trans
      ((stable m2 firstOffset clock (by decide)).trans (stable s.mem latestOffset sample (by decide)))))
  have one : Fetched base s [readAt base 0 (latestPtr s)] q1 := by
    apply fetchedOne (s := s) (i := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩) 0 e.image e.running (by rw [zeroBase]; exact e.pc) (by decide +kernel)
    · change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := Int.ofNat 0}), 3⟩ s = _
      rw [loadWord s .rsi .rsi (Int.ofNat 0) 3 e.running]
      change move s .rsi (s.mem.readSize .q (latestPtr s + 0#64)) (s.rip + 3#64) = _
      rw [BitVec.add_zero, e.pc]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Value.trunc, readAt, e.pc, zeroBase, latestPtr]
  have two : Fetched base q1 [writeAt base 3 (conn s + latestOffset)] q2 := by
    apply fetchedOne (s := q1) (i := ⟨.mov .q (.mem {base := some .rdi, disp := 0x8d0}) (.reg .rsi), 7⟩) 3 e.image e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat 0x8d0}) (.reg .rsi), 7⟩ q1 = _
      rw [storeWord q1 .rsi (Int.ofNat 0x8d0) e.running]
      change store q1 (conn s + latestOffset) sample (relativeAddress base 3 + BitVec.ofNat 64 7) = _
      rw [relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have three : Fetched base q2 [readAt base 10 (conn s + firstOffset)] q3 := by
    apply fetchedOne (s := q2) (i := ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 0x8f0}) (.imm (-1)), 8⟩) 10 im2 e.running rfl (by decide +kernel)
    · rw [cmpSentinel q2 e.running]
      change compare q2 (m2.readSize .q (conn s + firstOffset)) unset
        (relativeAddress base 10 + BitVec.ofNat 64 8) = _
      rw [firstRead, relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have four : Fetched base q3 [pureAt base 18] q4 := by
    apply fetchedOne (s := q3) (i := ⟨.jcc .ne 39, 2⟩) 18 im2 e.running rfl (by decide +kernel)
    · rw [branchInit q3 e.running (compareInitZero q2 (before s).first init)]
      change {q3 with rip := relativeAddress base 18 + BitVec.ofNat 64 2} = _
      rw [relativeNext]
      try rfl
    · rfl
  have five : Fetched base q4 [readAt base 20 (nowPtr s)] q5 := by
    apply fetchedOne (s := q4) (i := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩) 20 im2 e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := Int.ofNat 0}), 3⟩ q4 = _
      rw [loadWord q4 .rax .rcx (Int.ofNat 0) 3 e.running]
      change move q4 .rax (m2.readSize .q (nowPtr s + 0#64))
        (relativeAddress base 20 + BitVec.ofNat 64 3) = _
      rw [BitVec.add_zero, nowRead, relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, readAt, nowPtr, q4, q3, q2, q1, compare, move]
  have six : Fetched base q5 [writeAt base 23 (conn s + firstOffset)] q6 := by
    apply fetchedOne (s := q5) (i := ⟨.mov .q (.mem {base := some .rdi, disp := 0x8f0}) (.reg .rax), 7⟩) 23 im2 e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat 0x8f0}) (.reg .rax), 7⟩ q5 = _
      rw [storeWord q5 .rax (Int.ofNat 0x8f0) e.running]
      change store q5 (conn s + firstOffset) clock (relativeAddress base 23 + BitVec.ofNat 64 7) = _
      rw [relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have seven : Fetched base q6 [writeAt base 30 (conn s + minimumOffset)] q7 := by
    apply fetchedOne (s := q6) (i := ⟨.mov .q (.mem {base := some .rdi, disp := 0x8d8}) (.reg .rsi), 7⟩) 30 im6 e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat 0x8d8}) (.reg .rsi), 7⟩ q6 = _
      rw [storeWord q6 .rsi (Int.ofNat 0x8d8) e.running]
      change store q6 (conn s + minimumOffset) sample (relativeAddress base 30 + BitVec.ofNat 64 7) = _
      rw [relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have eight : Fetched base q7 [writeAt base 37 (conn s + smoothedOffset)] q8 := by
    apply fetchedOne (s := q7) (i := ⟨.mov .q (.mem {base := some .rdi, disp := 0x8e0}) (.reg .rsi), 7⟩) 37 im7 e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat 0x8e0}) (.reg .rsi), 7⟩ q7 = _
      rw [storeWord q7 .rsi (Int.ofNat 0x8e0) e.running]
      change store q7 (conn s + smoothedOffset) sample (relativeAddress base 37 + BitVec.ofNat 64 7) = _
      rw [relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have nine : Fetched base q8 [pureAt base 44] q9 := by
    apply fetchedOne (s := q8) (i := ⟨.shift .shr .q (.reg .rsi) (.imm8 1), 3⟩) 44 im8 e.running rfl (by decide +kernel)
    · rw [shiftWord q8 e.running]
      change shifted q8 sample (relativeAddress base 44 + BitVec.ofNat 64 3) = _
      rw [relativeNext]
      try rfl
    · rfl
  have ten : Fetched base q9 [writeAt base 47 (conn s + varianceOffset)] q10 := by
    apply fetchedOne (s := q9) (i := ⟨.mov .q (.mem {base := some .rdi, disp := 0x8e8}) (.reg .rsi), 7⟩) 47 im8 e.running rfl (by decide +kernel)
    · change step ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat 0x8e8}) (.reg .rsi), 7⟩ q9 = _
      rw [storeWord q9 .rsi (Int.ofNat 0x8e8) e.running]
      change store q9 (conn s + varianceOffset) (sample >>> (1 : Nat)) (relativeAddress base 47 + BitVec.ofNat 64 7) = _
      rw [relativeNext]
      try rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, writeAt, readAt, conn,
        latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset,
        q9, q8, q7, q6, q5, q4, q3, q2, q1, shifted, compare, move, Cpu.undefBit]
  have eleven : Fetched base q10 [pureAt base 54] q11 := by
    apply fetchedOne (s := q10) (i := ⟨.jmp (.rel 177), 5⟩) 54 im10 e.running rfl (by decide +kernel)
    · have target : q10.rip + 5#64 + 177#64 = relativeAddress base 236 := by
        change relativeAddress base 54 + BitVec.ofNat 64 5 + BitVec.ofNat 64 177 = _
        rw [relativeNext, relativeNext]
        try rfl
      rw [jumpInit q10 e.running (by rw [target]; exact e.canonicalCode 236 (by decide)), target]
      try rfl
    · rfl
  have twelve : Fetched base q11 [pureAt base 236] q12 := by
    apply fetchedOne (s := q11) (i := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) 236 im10 e.running rfl (by decide +kernel)
    · rw [clearRax q11 e.running]
      change cleared q11 (relativeAddress base 236 + BitVec.ofNat 64 2) = _
      rw [relativeNext]
      try rfl
    · rfl
  have thirteen : Fetched base q12 [readAt base 238 s.regs.rsp] q13 := by
    apply fetchedOne (s := q12) (i := ⟨.ret, 1⟩) 238 im10 e.running rfl (by decide +kernel)
    · have target : canonical (q12.mem.readSize .q q12.regs.rsp) = true := by
        change canonical (m10.readSize .q s.regs.rsp) = true
        rw [returnRead]
        exact e.returnAddress
      rw [ret q12 e.running target]
      change {q12 with regs := {q12.regs with rsp := q12.regs.rsp + 8}, rip := m10.readSize .q s.regs.rsp} = _
      rw [returnRead]
      try rfl
    · rfl
  refine ⟨q13, ?_, ?_, ?_, ?_⟩
  · have replay := fetchedJoin one (fetchedJoin two (fetchedJoin three (fetchedJoin four (fetchedJoin five
      (fetchedJoin six (fetchedJoin seven (fetchedJoin eight (fetchedJoin nine
      (fetchedJoin ten (fetchedJoin eleven (fetchedJoin twelve thirteen)))))))))))
    simpa [expectedTrace, init, readAt, writeAt, pureAt] using replay
  · rw [referenceMemory, firstEstimate _ _ _ _ _ _ init]
    change m10 = writeEstimate (fun m a v => m.writeSize .q a v) s.mem (conn s)
      (decide ((before s).first = unset)) _
    simp only [init, decide_true, writeEstimate, if_true, m10, m8, m7, m6, m2, clock, sample]
  · refine ⟨rfl, rfl, rfl, ?_, e.running, rfl⟩
    intro r a c d si e8 e9 e10 e11 sp
    cases r <;> (first | contradiction | rfl)
  · simp [expectedTrace, init]

#print axioms initializes

private theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Word) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

private def moved (s : Cpu) (r : GPR) (v : Word) (n : Nat) : Cpu :=
  move s r v (s.rip + BitVec.ofNat 64 n)

private theorem moveReg (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg r), n⟩ s = moved s d (s.regs.get r) n := by
  simp [moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.zext,
    Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem compareReg (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg d) (.reg r), n⟩ s =
      compare s (s.regs.get d) (s.regs.get r) (s.rip + BitVec.ofNat 64 n) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]

private theorem subReg (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg d) (.reg r), n⟩ s =
      moved {s with flags := Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags}
        d (s.regs.get d - s.regs.get r) n := by
  simp [moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, allOnes, Flags.subResult]

private theorem addReg (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.reg r), n⟩ s =
      moved {s with flags := Flags.add .q (s.regs.get d) (s.regs.get r) s.flags}
        d (s.regs.get d + s.regs.get r) n := by
  simp [moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem negReg (s : Cpu) (d : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.un .neg .q (.reg d), n⟩ s =
      moved {s with flags := Flags.neg .q (s.regs.get d) s.flags} d (-s.regs.get d) n := by
  simp [moved, move, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, allOnes, Flags.subResult]

private def shiftReg (s : Cpu) (d : GPR) (amount n : Nat) : Cpu :=
  let w := s.regs.get d
  let res := w >>> amount
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  moved {s with flags := Flags.shiftFlags .shr .q w res amount cf ofl af s.flags} d res n

private theorem shiftTwo (s : Cpu) (d : GPR) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg d) (.imm8 2), 4⟩ s = shiftReg s d 2 4 := by
  simp [shiftReg, moved, move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Flags.shiftCount, Value.trunc, Size.mask, Value.writeView, allOnes]

private theorem shiftThree (s : Cpu) (d : GPR) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg d) (.imm8 3), 4⟩ s = shiftReg s d 3 4 := by
  simp [shiftReg, moved, move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Flags.shiftCount, Value.trunc, Size.mask, Value.writeView, allOnes]

private def maskedReg (s : Cpu) (d : GPR) (mask : Word) (n : Nat) : Cpu :=
  let (af, s) := s.undefBit
  let v := s.regs.get d &&& mask
  moved {s with flags := Flags.logic .d v af s.flags} d v n

private theorem maskThree (s : Cpu) (d : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .and .d (.reg d) (.imm 3), len⟩ s = maskedReg s d 3 len := by
  simp [maskedReg, moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

private theorem maskSeven (s : Cpu) (d : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .and .d (.reg d) (.imm 7), len⟩ s = maskedReg s d 7 len := by
  simp [maskedReg, moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

private def borrow (s : Cpu) (d : GPR) (n : Nat) : Cpu :=
  moved {s with flags := Flags.sbb .q (s.regs.get d) 0 s.flags.cf s.flags}
    d (s.regs.get d - (if s.flags.cf then 1 else 0)) n



private theorem subtractBorrow (s : Cpu) (d : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .sbb .q (.reg d) (.imm 0), n⟩ s = borrow s d n := by
  simp [borrow, moved, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, allOnes, Flags.sbbResult, Flags.carryVal]

private theorem branch (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + (↑disp : Word)) = true) :
    step ⟨.jcc cc disp, 2⟩ s =
      {s with rip := if cc.eval s.flags then s.rip + 2#64 + (↑disp : Word) else s.rip + 2#64} := by
  by_cases h : cc.eval s.flags <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, h, Cpu.setRipChecked, Cpu.setRip, target]

private def tested (s : Cpu) (w : Word) : Cpu :=
  let (af, s) := s.undefBit
  {s with flags := Flags.logic .q (w &&& 8) af s.flags, rip := s.rip + 8}

private theorem testFlags (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.mem {base := some .rdi, disp := 72}) (.imm 8), 8⟩ s =
      tested s (s.mem.readSize .q (conn s + flagsOffset)) := by
  simp [tested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Cpu.undefBit,
    Regs.get, Value.trunc, Size.mask, allOnes, conn, flagsOffset]

private theorem testZero (s : Cpu) (v : Word) : (tested s v).flags.zf = !confirmed v := by
  simp only [tested, Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
    Size.mask, allOnes]
  change (v &&& 8#64 &&& 18446744073709551615#64 == 0#64) = !v.getLsbD 3

  rw [allOnes]

  change (v &&& 8#64 == 0#64) = !v.getLsbD 3
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have mask (i : Nat) (hi : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [show 8#64 = BitVec.ofNat 64 (2^3) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [hi]
  cases h : v.getLsbD 3
  · simp only [Bool.not_false, iff_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases e : 3 = i
    · subst i; simpa only [decide_true, Bool.and_true] using h
    · simp [e]
  · simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    intro z
    have eq := congrArg (fun x : Word => x.getLsbD 3) z
    change (v &&& 8#64).getLsbD 3 = (0#64).getLsbD 3 at eq
    rw [BitVec.getLsbD_and, h, mask 3 (by decide), BitVec.getLsbD_zero] at eq
    simp at eq


private theorem fetchedLoad {base : Word} {s : Cpu} (d addr : GPR) (disp : Nat) (off len : Nat)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base off)
    (decoded : decode (bytes.drop off) =
      some ⟨.mov .q (.reg d) (.mem {base := some addr, disp := Int.ofNat disp}), len⟩) :
    Fetched base s [readAt base off (s.regs.get addr + BitVec.ofNat 64 disp)]
      (move s d (s.mem.readSize .q (s.regs.get addr + BitVec.ofNat 64 disp))
        (relativeAddress base (off + len))) := by
  apply fetchedOne off image live pc decoded
  · rw [loadWord s d addr (Int.ofNat disp) len live, pc, relativeNext]
    rfl
  · simp [observe, readAt, Ea.addr, Ea.offset, Value.trunc, Size.mask, allOnes, pc]
    rfl

private theorem fetchedStore {base : Word} {s : Cpu} (r : GPR) (disp off : Nat)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base off)
    (decoded : decode (bytes.drop off) =
      some ⟨.mov .q (.mem {base := some .rdi, disp := Int.ofNat disp}) (.reg r), 7⟩) :
    Fetched base s [writeAt base off (s.regs.rdi + BitVec.ofNat 64 disp)]
      (store s (s.regs.rdi + BitVec.ofNat 64 disp) (s.regs.get r) (relativeAddress base (off + 7))) := by
  apply fetchedOne off image live pc decoded
  · rw [storeWord s r (Int.ofNat disp) live, pc]
    change store s (s.regs.rdi + BitVec.ofNat 64 disp) (s.regs.get r)
      (relativeAddress base off + BitVec.ofNat 64 7) = _
    rw [relativeNext]
  · simp [observe, writeAt, Ea.addr, Ea.offset, Value.trunc, Size.mask, allOnes, pc, Regs.get]
    rfl

private theorem codeTarget {base : Word} {s : Cpu} (e : Entry base s) (off : Nat)
    (h : off < bytes.length) : canonical (relativeAddress base off) = true :=
  e.canonicalCode off h

private theorem branchTarget {base : Word} {s t : Cpu} (e : Entry base s) (off jump : Nat)
    (pc : t.rip = relativeAddress base off) (bound : off + 2 + jump < bytes.length) :
    canonical (t.rip + 2#64 + (↑(Int.ofNat jump) : Word)) = true := by
  change canonical (t.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 jump) = true
  rw [pc, relativeNext, relativeNext]
  exact codeTarget e _ bound

private theorem readAfterField {s : Cpu} (m : Mem) (a b value : Word)
    (order : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (aRoom : a.toNat + 8 ≤ 0x9d8) (bRoom : b.toNat + 8 ≤ 0x9d8) :
    (m.writeSize .q (conn s + b) value).readSize .q (conn s + a) = m.readSize .q (conn s + a) :=
  output_preserves_return m _ _ _ (fun i j hi hj => fieldApartWord (conn s) a b order aRoom bRoom i hi j hj)

private theorem readAfterInput {s : Cpu} (m : Mem) (a off value : Word)
    (room : off.toNat + 8 ≤ connectionSize) (apart : Apart (conn s) connectionSize a 8) :
    (m.writeSize .q (conn s + off) value).readSize .q a = m.readSize .q a :=
  output_preserves_return m _ _ _ (fun i j hi hj => inputApart _ _ off room apart i hi j hj)


private theorem fetchedPure {base : Word} {s t : Cpu} {i : Instr} (off : Nat)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base off) (decoded : decode (bytes.drop off) = some i)
    (execute : step i s = t) (observation : observe s i = (s.rip, none, none)) :
    Fetched base s [pureAt base off] t :=
  fetchedOne off image live pc decoded execute (observation.trans
    (congrArg (fun a => (a, none, none)) pc))

private theorem branchTo {base : Word} {s t : Cpu} (e : Entry base s)
    (off jump : Nat) (cc : Cc)
    (live : t.ms = none) (pc : t.rip = relativeAddress base off)
    (bound : off + 2 + jump < bytes.length) :
    step ⟨.jcc cc (Int.ofNat jump), 2⟩ t =
      {t with rip := if cc.eval t.flags then relativeAddress base (off + 2 + jump)
                    else relativeAddress base (off + 2)} := by
  rw [branch t cc (Int.ofNat jump) live (branchTarget e off jump pc bound)]
  change {t with rip := if cc.eval t.flags then t.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 jump
                        else t.rip + BitVec.ofNat 64 2} = _
  simp only [pc, relativeNext]

private theorem compareAE (s : Cpu) (a b : Word) (pc : Word) :
    Cc.eval .ae (compare s a b pc).flags = !(decide (a.toNat < b.toNat)) := by
  exact congrArg Bool.not (carry a b s.flags)

private theorem compareB (s : Cpu) (a b : Word) (pc : Word) :
    Cc.eval .b (compare s a b pc).flags = decide (a.toNat < b.toNat) :=
  carry a b s.flags

set_option maxHeartbeats 3000000

private theorem getSetOther (regs : Regs) (w : Word) (dst r : GPR) (other : r ≠ dst) :
    (regs.set dst w).get r = regs.get r := by
  cases dst <;> cases r <;> (first | contradiction | rfl)

private theorem weight4 (base : Word) (s : Cpu) (image : memoryImage base s.mem = bytes)
    (live : s.ms = none) (pc : s.rip = relativeAddress base 148) :
    ∃ t, Fetched base s ([148, 151, 155, 158, 161, 164, 168, 171, 174, 178, 181].map (pureAt base)) t ∧
      t.regs.r8 = weighted 2 3 s.regs.rdx s.regs.r11 ∧ t.mem = s.mem ∧
      t.rip = relativeAddress base 185 ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r11 →
        t.regs.get r = s.regs.get r) ∧ ambient t = ambient s := by
  let q148 := s
  let q151 := moved q148 .rax (q148.regs.get .rdx) 3
  let q155 := shiftReg q151 .rax 2 4
  let q158 := moved q155 .r8 (q155.regs.get .rdx) 3
  let q161 := moved {q158 with flags := Flags.sub .q (q158.regs.get .r8) (q158.regs.get .rax) q158.flags} .r8 ((q158.regs.get .r8) - (q158.regs.get .rax)) 3
  let q164 := moved q161 .rcx (q161.regs.get .r11) 3
  let q168 := shiftReg q164 .rcx 2 4
  let q171 := moved {q168 with flags := Flags.add .q (q168.regs.get .r8) (q168.regs.get .rcx) q168.flags} .r8 ((q168.regs.get .r8) + (q168.regs.get .rcx)) 3
  let q174 := maskedReg q171 .rdx 3 3
  let q178 := maskedReg q174 .r11 3 4
  let q181 := compare q178 (q178.regs.get .r11) (q178.regs.get .rdx) (q178.rip + BitVec.ofNat 64 3)
  let q185 := borrow q181 .r8 4
  have pc148 : q148.rip = relativeAddress base 148 := pc
  have pc151 : q151.rip = relativeAddress base 151 := by
    change q148.rip + BitVec.ofNat 64 3 = _
    rw [pc148, relativeNext]
  have f148 : Fetched base q148 [pureAt base 148] q151 := by
    apply fetchedOne (s := q148) (i := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩) 148 image live pc148 (by decide +kernel)
    · exact moveReg q148 .rax .rdx 3 live
    · exact congrArg (fun address => (address, none, none)) pc148
  have pc155 : q155.rip = relativeAddress base 155 := by
    change q151.rip + BitVec.ofNat 64 4 = _
    rw [pc151, relativeNext]
  have f151 : Fetched base q151 [pureAt base 151] q155 := by
    apply fetchedOne (s := q151) (i := ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩) 151 image live pc151 (by decide +kernel)
    · exact shiftTwo q151 .rax live
    · exact congrArg (fun address => (address, none, none)) pc151
  have pc158 : q158.rip = relativeAddress base 158 := by
    change q155.rip + BitVec.ofNat 64 3 = _
    rw [pc155, relativeNext]
  have f155 : Fetched base q155 [pureAt base 155] q158 := by
    apply fetchedOne (s := q155) (i := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩) 155 image live pc155 (by decide +kernel)
    · exact moveReg q155 .r8 .rdx 3 live
    · exact congrArg (fun address => (address, none, none)) pc155
  have pc161 : q161.rip = relativeAddress base 161 := by
    change q158.rip + BitVec.ofNat 64 3 = _
    rw [pc158, relativeNext]
  have f158 : Fetched base q158 [pureAt base 158] q161 := by
    apply fetchedOne (s := q158) (i := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩) 158 image live pc158 (by decide +kernel)
    · exact subReg q158 .r8 .rax 3 live
    · exact congrArg (fun address => (address, none, none)) pc158
  have pc164 : q164.rip = relativeAddress base 164 := by
    change q161.rip + BitVec.ofNat 64 3 = _
    rw [pc161, relativeNext]
  have f161 : Fetched base q161 [pureAt base 161] q164 := by
    apply fetchedOne (s := q161) (i := ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩) 161 image live pc161 (by decide +kernel)
    · exact moveReg q161 .rcx .r11 3 live
    · exact congrArg (fun address => (address, none, none)) pc161
  have pc168 : q168.rip = relativeAddress base 168 := by
    change q164.rip + BitVec.ofNat 64 4 = _
    rw [pc164, relativeNext]
  have f164 : Fetched base q164 [pureAt base 164] q168 := by
    apply fetchedOne (s := q164) (i := ⟨.shift .shr .q (.reg .rcx) (.imm8 2), 4⟩) 164 image live pc164 (by decide +kernel)
    · exact shiftTwo q164 .rcx live
    · exact congrArg (fun address => (address, none, none)) pc164
  have pc171 : q171.rip = relativeAddress base 171 := by
    change q168.rip + BitVec.ofNat 64 3 = _
    rw [pc168, relativeNext]
  have f168 : Fetched base q168 [pureAt base 168] q171 := by
    apply fetchedOne (s := q168) (i := ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩) 168 image live pc168 (by decide +kernel)
    · exact addReg q168 .r8 .rcx 3 live
    · exact congrArg (fun address => (address, none, none)) pc168
  have pc174 : q174.rip = relativeAddress base 174 := by
    change q171.rip + BitVec.ofNat 64 3 = _
    rw [pc171, relativeNext]
  have f171 : Fetched base q171 [pureAt base 171] q174 := by
    apply fetchedOne (s := q171) (i := ⟨.bin .and .d (.reg .rdx) (.imm 3), 3⟩) 171 image live pc171 (by decide +kernel)
    · exact maskThree q171 .rdx 3 live
    · exact congrArg (fun address => (address, none, none)) pc171
  have pc178 : q178.rip = relativeAddress base 178 := by
    change q174.rip + BitVec.ofNat 64 4 = _
    rw [pc174, relativeNext]
  have f174 : Fetched base q174 [pureAt base 174] q178 := by
    apply fetchedOne (s := q174) (i := ⟨.bin .and .d (.reg .r11) (.imm 3), 4⟩) 174 image live pc174 (by decide +kernel)
    · exact maskThree q174 .r11 4 live
    · exact congrArg (fun address => (address, none, none)) pc174
  have pc181 : q181.rip = relativeAddress base 181 := by
    change q178.rip + BitVec.ofNat 64 3 = _
    rw [pc178, relativeNext]
  have f178 : Fetched base q178 [pureAt base 178] q181 := by
    apply fetchedOne (s := q178) (i := ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩) 178 image live pc178 (by decide +kernel)
    · exact compareReg q178 .r11 .rdx 3 live
    · exact congrArg (fun address => (address, none, none)) pc178
  have pc185 : q185.rip = relativeAddress base 185 := by
    change q181.rip + BitVec.ofNat 64 4 = _
    rw [pc181, relativeNext]
  have f181 : Fetched base q181 [pureAt base 181] q185 := by
    apply fetchedOne (s := q181) (i := ⟨.bin .sbb .q (.reg .r8) (.imm 0), 4⟩) 181 image live pc181 (by decide +kernel)
    · exact subtractBorrow q181 .r8 4 live
    · exact congrArg (fun address => (address, none, none)) pc181
  refine ⟨q185, ?_, ?_, rfl, pc185, live, ?_, rfl⟩
  · exact fetchedJoin f148 (fetchedJoin f151 (fetchedJoin f155 (fetchedJoin f158 (fetchedJoin f161 (fetchedJoin f164 (fetchedJoin f168 (fetchedJoin f171 (fetchedJoin f174 (fetchedJoin f178 (f181))))))))))
  · change _ - (if _ then _ else _) = _
    simp only [weighted, q148, q151, q155, q158, q161, q164, q168, q171, q174, q178, q181, q185,
      moved, move, compare, shiftReg, maskedReg, borrow, Cpu.undefBit, Regs.set, Regs.get, carry, decide_eq_true_eq]
  · intro r ar cr dr e8 e11
    simp (disch := assumption) only [q148, q151, q155, q158, q161, q164, q168, q171, q174, q178, q181, q185, moved, move, compare, shiftReg,
      maskedReg, borrow, Cpu.undefBit, getSetOther]

private theorem weight8 (base : Word) (s : Cpu) (image : memoryImage base s.mem = bytes)
    (live : s.ms = none) (pc : s.rip = relativeAddress base 192) :
    ∃ t, Fetched base s ([192, 195, 199, 202, 205, 208, 212, 215, 219, 222, 225].map (pureAt base)) t ∧
      t.regs.r8 = weighted 3 7 s.regs.r10 s.regs.rsi ∧ t.mem = s.mem ∧
      t.rip = relativeAddress base 229 ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r10 → r ≠ .r11 →
        t.regs.get r = s.regs.get r) ∧ ambient t = ambient s := by
  let q192 := s
  let q195 := moved q192 .rax (q192.regs.get .r10) 3
  let q199 := shiftReg q195 .rax 3 4
  let q202 := moved q199 .r8 (q199.regs.get .r10) 3
  let q205 := moved {q202 with flags := Flags.sub .q (q202.regs.get .r8) (q202.regs.get .rax) q202.flags} .r8 ((q202.regs.get .r8) - (q202.regs.get .rax)) 3
  let q208 := moved q205 .rcx (q205.regs.get .rsi) 3
  let q212 := shiftReg q208 .rcx 3 4
  let q215 := moved {q212 with flags := Flags.add .q (q212.regs.get .r8) (q212.regs.get .rcx) q212.flags} .r8 ((q212.regs.get .r8) + (q212.regs.get .rcx)) 3
  let q219 := maskedReg q215 .r10 7 4
  let q222 := maskedReg q219 .rsi 7 3
  let q225 := compare q222 (q222.regs.get .rsi) (q222.regs.get .r10) (q222.rip + BitVec.ofNat 64 3)
  let q229 := borrow q225 .r8 4
  have pc192 : q192.rip = relativeAddress base 192 := pc
  have pc195 : q195.rip = relativeAddress base 195 := by
    change q192.rip + BitVec.ofNat 64 3 = _
    rw [pc192, relativeNext]
  have f192 : Fetched base q192 [pureAt base 192] q195 := by
    apply fetchedOne (s := q192) (i := ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩) 192 image live pc192 (by decide +kernel)
    · exact moveReg q192 .rax .r10 3 live
    · exact congrArg (fun address => (address, none, none)) pc192
  have pc199 : q199.rip = relativeAddress base 199 := by
    change q195.rip + BitVec.ofNat 64 4 = _
    rw [pc195, relativeNext]
  have f195 : Fetched base q195 [pureAt base 195] q199 := by
    apply fetchedOne (s := q195) (i := ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩) 195 image live pc195 (by decide +kernel)
    · exact shiftThree q195 .rax live
    · exact congrArg (fun address => (address, none, none)) pc195
  have pc202 : q202.rip = relativeAddress base 202 := by
    change q199.rip + BitVec.ofNat 64 3 = _
    rw [pc199, relativeNext]
  have f199 : Fetched base q199 [pureAt base 199] q202 := by
    apply fetchedOne (s := q199) (i := ⟨.mov .q (.reg .r8) (.reg .r10), 3⟩) 199 image live pc199 (by decide +kernel)
    · exact moveReg q199 .r8 .r10 3 live
    · exact congrArg (fun address => (address, none, none)) pc199
  have pc205 : q205.rip = relativeAddress base 205 := by
    change q202.rip + BitVec.ofNat 64 3 = _
    rw [pc202, relativeNext]
  have f202 : Fetched base q202 [pureAt base 202] q205 := by
    apply fetchedOne (s := q202) (i := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩) 202 image live pc202 (by decide +kernel)
    · exact subReg q202 .r8 .rax 3 live
    · exact congrArg (fun address => (address, none, none)) pc202
  have pc208 : q208.rip = relativeAddress base 208 := by
    change q205.rip + BitVec.ofNat 64 3 = _
    rw [pc205, relativeNext]
  have f205 : Fetched base q205 [pureAt base 205] q208 := by
    apply fetchedOne (s := q205) (i := ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩) 205 image live pc205 (by decide +kernel)
    · exact moveReg q205 .rcx .rsi 3 live
    · exact congrArg (fun address => (address, none, none)) pc205
  have pc212 : q212.rip = relativeAddress base 212 := by
    change q208.rip + BitVec.ofNat 64 4 = _
    rw [pc208, relativeNext]
  have f208 : Fetched base q208 [pureAt base 208] q212 := by
    apply fetchedOne (s := q208) (i := ⟨.shift .shr .q (.reg .rcx) (.imm8 3), 4⟩) 208 image live pc208 (by decide +kernel)
    · exact shiftThree q208 .rcx live
    · exact congrArg (fun address => (address, none, none)) pc208
  have pc215 : q215.rip = relativeAddress base 215 := by
    change q212.rip + BitVec.ofNat 64 3 = _
    rw [pc212, relativeNext]
  have f212 : Fetched base q212 [pureAt base 212] q215 := by
    apply fetchedOne (s := q212) (i := ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩) 212 image live pc212 (by decide +kernel)
    · exact addReg q212 .r8 .rcx 3 live
    · exact congrArg (fun address => (address, none, none)) pc212
  have pc219 : q219.rip = relativeAddress base 219 := by
    change q215.rip + BitVec.ofNat 64 4 = _
    rw [pc215, relativeNext]
  have f215 : Fetched base q215 [pureAt base 215] q219 := by
    apply fetchedOne (s := q215) (i := ⟨.bin .and .d (.reg .r10) (.imm 7), 4⟩) 215 image live pc215 (by decide +kernel)
    · exact maskSeven q215 .r10 4 live
    · exact congrArg (fun address => (address, none, none)) pc215
  have pc222 : q222.rip = relativeAddress base 222 := by
    change q219.rip + BitVec.ofNat 64 3 = _
    rw [pc219, relativeNext]
  have f219 : Fetched base q219 [pureAt base 219] q222 := by
    apply fetchedOne (s := q219) (i := ⟨.bin .and .d (.reg .rsi) (.imm 7), 3⟩) 219 image live pc219 (by decide +kernel)
    · exact maskSeven q219 .rsi 3 live
    · exact congrArg (fun address => (address, none, none)) pc219
  have pc225 : q225.rip = relativeAddress base 225 := by
    change q222.rip + BitVec.ofNat 64 3 = _
    rw [pc222, relativeNext]
  have f222 : Fetched base q222 [pureAt base 222] q225 := by
    apply fetchedOne (s := q222) (i := ⟨.bin .cmp .q (.reg .rsi) (.reg .r10), 3⟩) 222 image live pc222 (by decide +kernel)
    · exact compareReg q222 .rsi .r10 3 live
    · exact congrArg (fun address => (address, none, none)) pc222
  have pc229 : q229.rip = relativeAddress base 229 := by
    change q225.rip + BitVec.ofNat 64 4 = _
    rw [pc225, relativeNext]
  have f225 : Fetched base q225 [pureAt base 225] q229 := by
    apply fetchedOne (s := q225) (i := ⟨.bin .sbb .q (.reg .r8) (.imm 0), 4⟩) 225 image live pc225 (by decide +kernel)
    · exact subtractBorrow q225 .r8 4 live
    · exact congrArg (fun address => (address, none, none)) pc225
  refine ⟨q229, ?_, ?_, rfl, pc229, live, ?_, rfl⟩
  · exact fetchedJoin f192 (fetchedJoin f195 (fetchedJoin f199 (fetchedJoin f202 (fetchedJoin f205 (fetchedJoin f208 (fetchedJoin f212 (fetchedJoin f215 (fetchedJoin f219 (fetchedJoin f222 (f225))))))))))
  · change _ - (if _ then _ else _) = _
    simp only [weighted, q192, q195, q199, q202, q205, q208, q212, q215, q219, q222, q225, q229,
      moved, move, compare, shiftReg, maskedReg, borrow, Cpu.undefBit, Regs.set, Regs.get, carry, decide_eq_true_eq]
  · intro r ar cr dr sr e8 e10 e11
    simp (disch := assumption) only [q192, q195, q199, q202, q205, q208, q212, q215, q219, q222, q225, q229, moved, move, compare, shiftReg,
      maskedReg, borrow, Cpu.undefBit, getSetOther]

private theorem repeatedEntry (base : Word) (s : Cpu) (e : Entry base s)
    (later : (before s).first ≠ unset) :
    let sample := latest s
    let m := s.mem.writeSize .q (conn s + latestOffset) sample
    ∃ t, Fetched base s
      [readAt base 0 (latestPtr s), writeAt base 3 (conn s + latestOffset),
        readAt base 10 (conn s + firstOffset), pureAt base 18] t ∧
      t.mem = m ∧ t.rip = relativeAddress base 59 ∧ t.ms = none ∧
      t.regs = s.regs.set .rsi sample ∧ ambient t = ambient s := by
  let sample := latest s
  let m := s.mem.writeSize .q (conn s + latestOffset) sample
  let q1 := move s .rsi sample (relativeAddress base 3)
  let q2 := {q1 with mem := m, rip := relativeAddress base 10}
  let q3 := compare q2 (before s).first unset (relativeAddress base 18)
  let q4 := {q3 with rip := relativeAddress base 59}
  have im2 := preserveImage e s.mem latestOffset sample (by decide) e.image
  have firstRead : m.readSize .q (conn s + firstOffset) = (before s).first :=
    readAfterField (s := s) s.mem firstOffset latestOffset sample (by decide) (by decide) (by decide)
  have f0 : Fetched base s [readAt base 0 (latestPtr s)] q1 := by
    simpa [latestPtr, latest, sample, Regs.get] using
      fetchedLoad .rsi .rsi 0 0 3 e.image e.running (by rw [zeroBase]; exact e.pc) (by decide +kernel)
  have f3 : Fetched base q1 [writeAt base 3 (conn s + latestOffset)] q2 := by
    exact fetchedStore .rsi 0x8d0 3 e.image e.running (show q1.rip = _ from rfl) (by decide +kernel)
  have f10 : Fetched base q2 [readAt base 10 (conn s + firstOffset)] q3 := by
    apply fetchedOne (s := q2) (i := ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 0x8f0}) (.imm (-1)), 8⟩)
      10 im2 e.running rfl (by decide +kernel)
    · rw [cmpSentinel q2 e.running]
      change compare q2 (m.readSize .q (conn s + firstOffset)) unset
        (relativeAddress base 10 + BitVec.ofNat 64 8) = _
      rw [firstRead, relativeNext]
      try rfl
    · simp [observe, readAt, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc,
        conn, firstOffset, q2, q1, move]
  have f18 : Fetched base q3 [pureAt base 18] q4 := by
    apply fetchedOne (s := q3) (i := ⟨.jcc .ne (Int.ofNat 39), 2⟩)
      18 im2 e.running rfl (by decide +kernel)
    · rw [branch q3 .ne (Int.ofNat 39) e.running (branchTarget e 18 39 (show q3.rip = _ from rfl) (by decide))]
      have z : q3.flags.zf = false := by
        change (Flags.sub .q (before s).first unset q2.flags).zf = false
        simp [zero, later]
      simp only [Cc.eval, z, Bool.not_false, if_true]
      change {q3 with rip := relativeAddress base 18 + BitVec.ofNat 64 2 + BitVec.ofNat 64 39} = _
      rw [relativeNext, relativeNext]
    · rfl
  exact ⟨q4, fetchedJoin f0 (fetchedJoin f3 (fetchedJoin f10 f18)), rfl, rfl, e.running, rfl, rfl⟩

private theorem repeatedMin (base : Word) (s t : Cpu) (e : Entry base s)
    (tm : t.mem = s.mem.writeSize .q (conn s + latestOffset) (latest s))
    (pc : t.rip = relativeAddress base 59) (live : t.ms = none)
    (regs : t.regs = s.regs.set .rsi (latest s)) :
    let sample := latest s
    let low := minWord sample (before s).minimum
    let mem := t.mem.writeSize .q (conn s + minimumOffset) low
    ∃ u, Fetched base t ([readAt base 59 (conn s + minimumOffset), pureAt base 66, pureAt base 69] ++
        (if sample.toNat < (before s).minimum.toNat then [pureAt base 71] else []) ++
        [writeAt base 74 (conn s + minimumOffset)]) u ∧
      u.mem = mem ∧ u.rip = relativeAddress base 81 ∧ u.ms = none ∧
      u.regs = t.regs.set .r8 low ∧ ambient u = ambient t := by
  let sample := latest s
  let old := (before s).minimum
  let low := minWord sample old
  let q66 := move t .r8 old (relativeAddress base 66)
  let q69 := compare q66 sample old (relativeAddress base 69)
  let q71 := {q69 with rip := relativeAddress base 71}
  let q74 := move q69 .r8 low (relativeAddress base 74)
  let q81 := store q74 (conn s + minimumOffset) low (relativeAddress base 81)
  have readMin : t.mem.readSize .q (conn s + minimumOffset) = old := by
    rw [tm]
    exact readAfterField (s := s) s.mem minimumOffset latestOffset sample (by decide) (by decide) (by decide)
  have connEq : t.regs.rdi = conn s := by rw [regs]; rfl
  have sampleEq : t.regs.rsi = sample := by rw [regs]; rfl
  have im : memoryImage base t.mem = bytes := by
    rw [tm]
    exact preserveImage e s.mem latestOffset sample (by decide) e.image
  have f59 : Fetched base t [readAt base 59 (conn s + minimumOffset)] q66 := by
    have h := fetchedLoad .r8 .rdi 2264 59 7 im live pc (by decide +kernel)
    change Fetched base t [readAt base 59 (t.regs.rdi + minimumOffset)]
      (move t .r8 (t.mem.readSize .q (t.regs.rdi + minimumOffset)) (relativeAddress base 66)) at h
    rwa [connEq, readMin] at h
  have f66 : Fetched base q66 [pureAt base 66] q69 := by
    apply fetchedPure (s := q66) (i := ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩)
      66 im live rfl (by decide +kernel)
    · rw [compareReg q66 .rsi .r8 3 live]
      change compare q66 t.regs.rsi old (relativeAddress base 66 + BitVec.ofNat 64 3) = _
      rw [sampleEq, relativeNext]
    · rfl
  have doBranch := branchTo e 69 3 .ae (show q69.ms = none from live)
    (show q69.rip = _ from rfl) (by decide +kernel)
  have f69 : Fetched base q69 ([pureAt base 69] ++
      if sample.toNat < old.toNat then [pureAt base 71] else []) q74 := by
    by_cases h : sample.toNat < old.toNat
    · rw [if_pos h]
      have one : Fetched base q69 [pureAt base 69] q71 := by
        apply fetchedPure (s := q69) (i := ⟨.jcc .ae (Int.ofNat 3), 2⟩) 69 im live rfl (by decide +kernel)
        · rw [doBranch, compareAE q66 sample old (relativeAddress base 69)]
          simp [h, q71]
        · rfl
      have two : Fetched base q71 [pureAt base 71] q74 := by
        apply fetchedPure (s := q71) (i := ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩) 71 im live rfl (by decide +kernel)
        · rw [moveReg q71 .r8 .rsi 3 live]
          simp [moved, move, q74, q71, q69, compare, q66, Regs.get, Regs.set, low, minWord, h,
            sampleEq, relativeAddress, BitVec.add_assoc]
        · rfl
      exact fetchedJoin one two
    · rw [if_neg h]
      apply fetchedPure (s := q69) (i := ⟨.jcc .ae (Int.ofNat 3), 2⟩) 69 im live rfl (by decide +kernel)
      · rw [doBranch, compareAE q66 sample old (relativeAddress base 69)]
        simp [h, q74, q69, compare, q66, move, low, minWord, Regs.set]
      · rfl
  have f74 : Fetched base q74 [writeAt base 74 (conn s + minimumOffset)] q81 := by
    have h := fetchedStore .r8 2264 74 (s := q74) im live rfl (by decide +kernel)
    change Fetched base q74 [writeAt base 74 (t.regs.rdi + minimumOffset)]
      (store q74 (t.regs.rdi + minimumOffset) low (relativeAddress base 81)) at h
    rwa [connEq] at h
  refine ⟨q81, ?_, rfl, rfl, live, ?_, rfl⟩
  · simpa only [List.append_assoc] using fetchedJoin f59 (fetchedJoin f66 (fetchedJoin f69 f74))
  · simp [q81, q74, q69, q66, store, move, compare, Regs.set, low, sample, old]

private theorem repeatedCap (base : Word) (s t : Cpu) (e : Entry base s)
    (tm : t.mem = (s.mem.writeSize .q (conn s + latestOffset) (latest s)).writeSize .q
      (conn s + minimumOffset) (minWord (latest s) (before s).minimum))
    (pc : t.rip = relativeAddress base 81) (live : t.ms = none)
    (rdi : t.regs.rdi = conn s) (rdx : t.regs.rdx = delayPtr s) :
    let d := delay s
    let lim := cap s
    let conf := confirmedHandshake s
    ∃ u, Fetched base t
      ([readAt base 81 (delayPtr s), readAt base 84 (conn s + flagsOffset), pureAt base 92] ++
        (if conf then [readAt base 94 (conn s + delayOffset), pureAt base 101, pureAt base 104] ++
          (if d.toNat < lim.toNat then [] else [pureAt base 106]) else [])) u ∧
      u.mem = t.mem ∧ u.rip = relativeAddress base 109 ∧ u.ms = none ∧
      u.regs.rdx = cappedDelay conf d lim ∧
      (∀ r : GPR, r ≠ .rcx → r ≠ .rdx → u.regs.get r = t.regs.get r) ∧ ambient u = ambient t := by
  let d := delay s
  let lim := cap s
  let flags := s.mem.readSize .q (conn s + flagsOffset)
  let conf := confirmedHandshake s
  let sample := latest s
  let low := minWord sample (before s).minimum
  let m := s.mem.writeSize .q (conn s + latestOffset) sample
  let q84 := move t .rdx d (relativeAddress base 84)
  let q92 := {tested q84 flags with rip := relativeAddress base 92}
  let q94 := {q92 with rip := relativeAddress base 94}
  let q101 := move q94 .rcx lim (relativeAddress base 101)
  let q104 := compare q101 d lim (relativeAddress base 104)
  let q106 := {q104 with rip := relativeAddress base 106}
  let q109C := move q104 .rdx (minWord d lim) (relativeAddress base 109)
  let q109U := {q92 with rip := relativeAddress base 109}
  have readDelay : t.mem.readSize .q (delayPtr s) = d := by
    rw [tm, readAfterInput (s := s) m _ minimumOffset low (by decide) e.separateDelay,
      readAfterInput (s := s) s.mem _ latestOffset sample (by decide) e.separateDelay]
    rfl
  have readFlags : t.mem.readSize .q (conn s + flagsOffset) = flags := by
    rw [tm, readAfterField (s := s) m flagsOffset minimumOffset low (by decide) (by decide) (by decide),
      readAfterField (s := s) s.mem flagsOffset latestOffset sample (by decide) (by decide) (by decide)]
  have readCap : t.mem.readSize .q (conn s + delayOffset) = lim := by
    rw [tm, readAfterField (s := s) m delayOffset minimumOffset low (by decide) (by decide) (by decide),
      readAfterField (s := s) s.mem delayOffset latestOffset sample (by decide) (by decide) (by decide)]
    rfl
  have im : memoryImage base t.mem = bytes := by
    rw [tm]
    exact preserveImage e m minimumOffset low (by decide) (preserveImage e s.mem latestOffset sample (by decide) e.image)
  have f81 : Fetched base t [readAt base 81 (delayPtr s)] q84 := by
    have h := fetchedLoad .rdx .rdx 0 81 3 im live pc (by decide +kernel)
    simpa [Regs.get, rdx, readDelay, q84] using h
  have f84 : Fetched base q84 [readAt base 84 (conn s + flagsOffset)] q92 := by
    apply fetchedOne (s := q84) (i := ⟨.bin .test .q (.mem {base := some .rdi, disp := 72}) (.imm 8), 8⟩)
      84 im live rfl (by decide +kernel)
    · rw [testFlags q84 live]
      change tested q84 (t.mem.readSize .q (t.regs.rdi + flagsOffset)) = _
      rw [rdi, readFlags]
      change {tested q84 flags with rip := relativeAddress base 84 + BitVec.ofNat 64 8} = _
      rw [relativeNext]
    · simp [observe, readAt, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, q84,
        move, rdi, flagsOffset]
  have test : Cc.eval .e q92.flags = !conf := testZero q84 flags
  have skipCap := branchTo e 92 15 .e (show q92.ms = none from live) (show q92.rip = _ from rfl) (by decide)
  cases hc : conf
  · have hc' : confirmedHandshake s = false := hc
    simp only [hc', Bool.false_eq_true, if_false, List.append_nil, cappedDelay]
    have f92 : Fetched base q92 [pureAt base 92] q109U := by
      apply fetchedPure (s := q92) (i := ⟨.jcc .e (Int.ofNat 15), 2⟩) 92 im live rfl (by decide +kernel)
      · rw [skipCap, test]
        simp [hc, q109U]
      · rfl
    refine ⟨q109U, ?_, rfl, rfl, live, ?_, ?_, rfl⟩
    · have all := fetchedJoin f81 (fetchedJoin f84 f92)
      exact all
    · rfl
    · intro r h1 h2
      simp (disch := assumption) only [q109U, q92, q84, tested, Cpu.undefBit, move, getSetOther]
  · have hc' : confirmedHandshake s = true := hc
    simp only [hc', if_true, cappedDelay]
    have f92 : Fetched base q92 [pureAt base 92] q94 := by
      apply fetchedPure (s := q92) (i := ⟨.jcc .e (Int.ofNat 15), 2⟩) 92 im live rfl (by decide +kernel)
      · rw [skipCap, test]
        simp [hc, q94]
      · rfl
    have f94 : Fetched base q94 [readAt base 94 (conn s + delayOffset)] q101 := by
      have h := fetchedLoad .rcx .rdi 2096 94 7 (s := q94) im live rfl (by decide +kernel)
      change Fetched base q94 [readAt base 94 (t.regs.rdi + delayOffset)]
        (move q94 .rcx (t.mem.readSize .q (t.regs.rdi + delayOffset)) (relativeAddress base 101)) at h
      rwa [rdi, readCap] at h
    have f101 : Fetched base q101 [pureAt base 101] q104 := by
      apply fetchedPure (s := q101) (i := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩)
        101 im live rfl (by decide +kernel)
      · rw [compareReg q101 .rdx .rcx 3 live]
        change compare q101 d lim (relativeAddress base 101 + BitVec.ofNat 64 3) = _
        rw [relativeNext]
      · rfl
    have minBranch := branchTo e 104 3 .b (show q104.ms = none from live)
      (show q104.rip = _ from rfl) (by decide)
    have f104 : Fetched base q104 ([pureAt base 104] ++
        if d.toNat < lim.toNat then [] else [pureAt base 106]) q109C := by
      by_cases h : d.toNat < lim.toNat
      · rw [if_pos h]
        apply fetchedPure (s := q104) (i := ⟨.jcc .b (Int.ofNat 3), 2⟩) 104 im live rfl (by decide +kernel)
        · rw [minBranch, compareB q101 d lim (relativeAddress base 104)]
          simp [h, q109C, q104, compare, q101, q94, q92, q84, tested, Cpu.undefBit, move, Regs.set, minWord]
        · rfl
      · rw [if_neg h]
        have a : Fetched base q104 [pureAt base 104] q106 := by
          apply fetchedPure (s := q104) (i := ⟨.jcc .b (Int.ofNat 3), 2⟩) 104 im live rfl (by decide +kernel)
          · rw [minBranch, compareB q101 d lim (relativeAddress base 104)]
            simp [h, q106]
          · rfl
        have b : Fetched base q106 [pureAt base 106] q109C := by
          apply fetchedPure (s := q106) (i := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩) 106 im live rfl (by decide +kernel)
          · rw [moveReg q106 .rdx .rcx 3 live]
            simp [h, q109C, q106, q104, compare, q101, move, moved, Regs.get, Regs.set, minWord, relativeAddress,
              BitVec.add_assoc]
          · rfl
        exact fetchedJoin a b
    refine ⟨q109C, ?_, rfl, rfl, live, rfl, ?_, rfl⟩
    · simpa only [List.append_assoc] using
        fetchedJoin f81 (fetchedJoin f84 (fetchedJoin f92 (fetchedJoin f94 (fetchedJoin f101 f104))))
    · intro r h1 h2
      simp (disch := assumption) only [q109C, q104, compare, q101, q94, q92, q84, tested, Cpu.undefBit, move, getSetOther]

private theorem repeatedAdjust (base : Word) (s t : Cpu) (e : Entry base s)
    (tm : t.mem = (s.mem.writeSize .q (conn s + latestOffset) (latest s)).writeSize .q
      (conn s + minimumOffset) (minWord (latest s) (before s).minimum))
    (pc : t.rip = relativeAddress base 109) (live : t.ms = none)
    (rdi : t.regs.rdi = conn s) (rsi : t.regs.rsi = latest s)
    (r8 : t.regs.r8 = minWord (latest s) (before s).minimum)
    (rdx : t.regs.rdx = cappedDelay (confirmedHandshake s) (delay s) (cap s)) :
    let sample := latest s
    let low := minWord sample (before s).minimum
    let capped := cappedDelay (confirmedHandshake s) (delay s) (cap s)
    let adjusted := adjustedSample sample low capped
    let old := (before s).smoothed
    ∃ u, Fetched base t
      ([109, 112, 115, 118].map (pureAt base) ++
       (if (sample - low).toNat < capped.toNat then [] else [pureAt base 120]) ++
       [readAt base 123 (conn s + smoothedOffset), pureAt base 130, pureAt base 133, pureAt base 136] ++
       (if old.toNat < adjusted.toNat then [pureAt base 138] else []) ++
       [readAt base 141 (conn s + varianceOffset)]) u ∧
      u.mem = t.mem ∧ u.rip = relativeAddress base 148 ∧ u.ms = none ∧
      u.regs.rsi = adjusted ∧ u.regs.r10 = old ∧ u.regs.r11 = difference old adjusted ∧
      u.regs.rdx = (before s).variance ∧
      (∀ r : GPR, r ≠ .rdx → r ≠ .rsi → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
        u.regs.get r = t.regs.get r) ∧ ambient u = ambient t := by
  let sample := latest s
  let low := minWord sample (before s).minimum
  let capped := cappedDelay (confirmedHandshake s) (delay s) (cap s)
  let adjusted := adjustedSample sample low capped
  let old := (before s).smoothed
  let var := (before s).variance
  let budget := sample - low
  let delta := difference old adjusted
  let m := s.mem.writeSize .q (conn s + latestOffset) sample
  let q112 := move t .r9 sample (relativeAddress base 112)
  let q115 := move {q112 with flags := Flags.sub .q sample low q112.flags}
    .r9 budget (relativeAddress base 115)
  let q118 := compare q115 budget capped (relativeAddress base 118)
  let q120 := {q118 with rip := relativeAddress base 120}
  let q123 := move (if budget.toNat < capped.toNat then q118 else
    {q118 with flags := Flags.sub .q sample capped q118.flags}) .rsi adjusted (relativeAddress base 123)
  let q130 := move q123 .r10 old (relativeAddress base 130)
  let q133 := move q130 .r11 old (relativeAddress base 133)
  let q136 := move {q133 with flags := Flags.sub .q old adjusted q133.flags}
    .r11 (old - adjusted) (relativeAddress base 136)
  let q138 := {q136 with rip := relativeAddress base 138}
  let q141 := move (if old.toNat < adjusted.toNat then
    {q136 with flags := Flags.neg .q (old - adjusted) q136.flags} else q136)
    .r11 delta (relativeAddress base 141)
  let q148 := move q141 .rdx var (relativeAddress base 148)
  have im : memoryImage base t.mem = bytes := by
    rw [tm]
    exact preserveImage e m minimumOffset low (by decide) (preserveImage e s.mem latestOffset sample (by decide) e.image)
  have readSmooth : t.mem.readSize .q (conn s + smoothedOffset) = old := by
    rw [tm, readAfterField (s := s) m smoothedOffset minimumOffset low (by decide) (by decide) (by decide),
      readAfterField (s := s) s.mem smoothedOffset latestOffset sample (by decide) (by decide) (by decide)]
    rfl
  have readVar : t.mem.readSize .q (conn s + varianceOffset) = var := by
    rw [tm, readAfterField (s := s) m varianceOffset minimumOffset low (by decide) (by decide) (by decide),
      readAfterField (s := s) s.mem varianceOffset latestOffset sample (by decide) (by decide) (by decide)]
    rfl
  have f109 : Fetched base t [pureAt base 109] q112 := by
    apply fetchedPure (s := t) (i := ⟨.mov .q (.reg .r9) (.reg .rsi), 3⟩)
      109 im live pc (by decide +kernel)
    · rw [moveReg t .r9 .rsi 3 live]
      change move t .r9 t.regs.rsi (t.rip + BitVec.ofNat 64 3) = _
      rw [rsi, pc, relativeNext]
    · rfl
  have f112 : Fetched base q112 [pureAt base 112] q115 := by
    apply fetchedPure (s := q112) (i := ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩)
      112 im live rfl (by decide +kernel)
    · rw [subReg q112 .r9 .r8 3 live]
      change move {q112 with flags := Flags.sub .q sample t.regs.r8 q112.flags} .r9
        (sample - t.regs.r8) (relativeAddress base 112 + BitVec.ofNat 64 3) = _
      rw [r8, relativeNext]
    · rfl
  have f115 : Fetched base q115 [pureAt base 115] q118 := by
    apply fetchedPure (s := q115) (i := ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩)
      115 im live rfl (by decide +kernel)
    · rw [compareReg q115 .r9 .rdx 3 live]
      change compare q115 budget t.regs.rdx (relativeAddress base 115 + BitVec.ofNat 64 3) = _
      rw [rdx, relativeNext]
    · rfl
  have q123Mem : q123.mem = t.mem := by
    by_cases h : budget.toNat < capped.toNat <;> simp [q123,h,q118,compare,q115,q112,move]
  have q123Live : q123.ms = none := by
    by_cases h : budget.toNat < capped.toNat <;> simp [q123,h,q118,compare,q115,q112,move,live]
  have q123Regs : q123.regs = (t.regs.set .r9 budget).set .rsi adjusted := by
    by_cases h : budget.toNat < capped.toNat <;> simp [q123,h,q118,compare,q115,q112,move,Regs.set]
  have q123Im : memoryImage base q123.mem = bytes := q123Mem ▸ im
  have f118 : Fetched base q118 ([pureAt base 118] ++
      if budget.toNat < capped.toNat then [] else [pureAt base 120]) q123 := by
    have br := branchTo e 118 3 .b (show q118.ms = none from live) (show q118.rip = _ from rfl) (by decide)
    by_cases h : budget.toNat < capped.toNat
    · rw [if_pos h]
      apply fetchedPure (s := q118) (i := ⟨.jcc .b (Int.ofNat 3), 2⟩) 118 im live rfl (by decide +kernel)
      · rw [br, compareB q115 budget capped (relativeAddress base 118)]
        have aa : adjusted = sample := if_pos h
        simp only [h, decide_true, if_true, q123, aa]
        change {q118 with rip := relativeAddress base 123} =
          {q118 with regs := q118.regs.set .rsi sample, rip := relativeAddress base 123}
        have oldSample : q118.regs.rsi = sample := rsi
        simp [Regs.set, ← oldSample]
      · rfl
    · rw [if_neg h]
      have a : Fetched base q118 [pureAt base 118] q120 := by
        apply fetchedPure (s := q118) (i := ⟨.jcc .b (Int.ofNat 3), 2⟩) 118 im live rfl (by decide +kernel)
        · rw [br, compareB q115 budget capped (relativeAddress base 118)]
          simp [h, q120]
        · rfl
      have b : Fetched base q120 [pureAt base 120] q123 := by
        apply fetchedPure (s := q120) (i := ⟨.bin .sub .q (.reg .rsi) (.reg .rdx), 3⟩)
          120 im live rfl (by decide +kernel)
        · rw [subReg q120 .rsi .rdx 3 live]
          change move {q120 with flags := Flags.sub .q t.regs.rsi t.regs.rdx q120.flags}
            .rsi (t.regs.rsi - t.regs.rdx) (relativeAddress base 120 + BitVec.ofNat 64 3) = _
          rw [rsi, rdx, relativeNext]
          have aa : adjusted = sample - capped := if_neg h
          simp only [q120,q123,h,if_false,aa,move]
          try rfl
        · rfl
      exact fetchedJoin a b
  have f123 : Fetched base q123 [readAt base 123 (conn s + smoothedOffset)] q130 := by
    have h := fetchedLoad .r10 .rdi 2272 123 7 q123Im q123Live (show q123.rip = _ from rfl) (by decide +kernel)
    change Fetched base q123 [readAt base 123 (q123.regs.rdi + smoothedOffset)]
      (move q123 .r10 (q123.mem.readSize .q (q123.regs.rdi + smoothedOffset)) (relativeAddress base 130)) at h
    have c : q123.regs.rdi = conn s := by rw [q123Regs]; exact rdi
    rwa [q123Mem, c, readSmooth] at h
  have f130 : Fetched base q130 [pureAt base 130] q133 := by
    apply fetchedPure (s := q130) (i := ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩)
      130 q123Im q123Live rfl (by decide +kernel)
    · rw [moveReg q130 .r11 .r10 3 q123Live]
      change move q130 .r11 old (relativeAddress base 130 + BitVec.ofNat 64 3) = _
      rw [relativeNext]
    · rfl
  have f133 : Fetched base q133 [pureAt base 133] q136 := by
    apply fetchedPure (s := q133) (i := ⟨.bin .sub .q (.reg .r11) (.reg .rsi), 3⟩)
      133 q123Im q123Live rfl (by decide +kernel)
    · rw [subReg q133 .r11 .rsi 3 q123Live]
      change move {q133 with flags := Flags.sub .q old q123.regs.rsi q133.flags} .r11
        (old - q123.regs.rsi) (relativeAddress base 133 + BitVec.ofNat 64 3) = _
      have aa : q123.regs.rsi = adjusted := by rw [q123Regs]; rfl
      rw [aa, relativeNext]
    · rfl
  have f136 : Fetched base q136 ([pureAt base 136] ++
      if old.toNat < adjusted.toNat then [pureAt base 138] else []) q141 := by
    have br := branchTo e 136 3 .ae (show q136.ms = none from q123Live) (show q136.rip = _ from rfl) (by decide)
    have cf : Cc.eval .ae q136.flags = !(decide (old.toNat < adjusted.toNat)) :=
      congrArg Bool.not (carry old adjusted q133.flags)
    by_cases h : old.toNat < adjusted.toNat
    · rw [if_pos h]
      have a : Fetched base q136 [pureAt base 136] q138 := by
        apply fetchedPure (s := q136) (i := ⟨.jcc .ae (Int.ofNat 3), 2⟩)
          136 q123Im q123Live rfl (by decide +kernel)
        · rw [br, cf]
          simp [h, q138]
        · rfl
      have b : Fetched base q138 [pureAt base 138] q141 := by
        apply fetchedPure (s := q138) (i := ⟨.un .neg .q (.reg .r11), 3⟩)
          138 q123Im q123Live rfl (by decide +kernel)
        · rw [negReg q138 .r11 3 q123Live]
          change move {q138 with flags := Flags.neg .q (old - adjusted) q138.flags}
            .r11 (-(old - adjusted)) (relativeAddress base 138 + BitVec.ofNat 64 3) = _
          rw [relativeNext]
          have signed : -(old - adjusted) = adjusted - old := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            ac_rfl
          simp only [q141, q138, h, delta, difference, if_true, move, signed]
          try rfl
        · rfl
      exact fetchedJoin a b
    · rw [if_neg h]
      apply fetchedPure (s := q136) (i := ⟨.jcc .ae (Int.ofNat 3), 2⟩)
        136 q123Im q123Live rfl (by decide +kernel)
      · rw [br, cf]
        simp [h, q141, delta, difference, q136, move, Regs.set]
      · rfl
  have q141Mem : q141.mem = t.mem := by
    by_cases h : old.toNat < adjusted.toNat <;> simp [q141,h,q136,q133,q130,move,q123Mem]
  have q141Live : q141.ms = none := by
    by_cases h : old.toNat < adjusted.toNat <;> simp [q141,h,q136,q133,q130,move,q123Live]
  have q141Regs : q141.regs = (q123.regs.set .r10 old).set .r11 delta := by
    by_cases h : old.toNat < adjusted.toNat <;> simp [q141,h,q136,q133,q130,move,Regs.set]
  have q141Im : memoryImage base q141.mem = bytes := q141Mem ▸ im
  have f141 : Fetched base q141 [readAt base 141 (conn s + varianceOffset)] q148 := by
    have h := fetchedLoad .rdx .rdi 2280 141 7 q141Im q141Live (show q141.rip = _ from rfl) (by decide +kernel)
    change Fetched base q141 [readAt base 141 (q141.regs.rdi + varianceOffset)]
      (move q141 .rdx (q141.mem.readSize .q (q141.regs.rdi + varianceOffset)) (relativeAddress base 148)) at h
    have c : q141.regs.rdi = conn s := by rw [q141Regs,q123Regs]; exact rdi
    rwa [q141Mem, c, readVar] at h
  have qr : q148.regs = ((((t.regs.set .r9 budget).set .rsi adjusted).set .r10 old).set .r11 delta).set .rdx var := by
    change q141.regs.set .rdx var = _
    rw [q141Regs, q123Regs]
  refine ⟨q148, ?_, q141Mem, rfl, q141Live, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [List.append_assoc] using fetchedJoin f109
      (fetchedJoin f112 (fetchedJoin f115 (fetchedJoin f118
        (fetchedJoin f123 (fetchedJoin f130 (fetchedJoin f133 (fetchedJoin f136 f141)))))))
  · rw [qr]; rfl
  · rw [qr]; rfl
  · rw [qr]; rfl
  · intro r h1 h2 h3 h4 h5
    rw [qr]
    simp (disch := assumption) only [getSetOther]
  · by_cases h1 : budget.toNat < capped.toNat <;> by_cases h2 : old.toNat < adjusted.toNat <;>
      simp [h1,h2,ambient,q148,q141,q136,q133,q130,q123,q118,q115,q112,move,compare,Flags.sub,Flags.neg, Flags.fromResult]

set_option maxHeartbeats 7000000 in
theorem repeats (base : Word) (s : Cpu) (e : Entry base s) (later : (before s).first ≠ unset) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 56 := by
  let sample := latest s
  let low := minWord sample (before s).minimum
  let capped := cappedDelay (confirmedHandshake s) (delay s) (cap s)
  let adjusted := adjustedSample sample low capped
  let old := (before s).smoothed
  let delta := difference old adjusted
  let variance := weighted 2 3 (before s).variance delta
  let smooth := weighted 3 7 old adjusted
  let m59 := s.mem.writeSize .q (conn s + latestOffset) sample
  let m81 := m59.writeSize .q (conn s + minimumOffset) low
  let m192 := m81.writeSize .q (conn s + varianceOffset) variance
  let m236 := m192.writeSize .q (conn s + smoothedOffset) smooth
  obtain ⟨q59, first, m1, p1, l1, r1, a1⟩ := repeatedEntry base s e later
  obtain ⟨q81, minimum, m2, p2, l2, r2, a2⟩ := repeatedMin base s q59 e m1 p1 l1 r1
  have m2' : q81.mem = m81 := by rw [m2,m1]
  have conn2 : q81.regs.rdi = conn s := by rw [r2,r1]; rfl
  have delay2 : q81.regs.rdx = delayPtr s := by rw [r2,r1]; rfl
  obtain ⟨q109, capTrace, m3, p3, l3, delay3, r3, a3⟩ := repeatedCap base s q81 e m2' p2 l2 conn2 delay2
  have m3' : q109.mem = m81 := m3.trans m2'
  have conn3 : q109.regs.rdi = conn s := (r3 .rdi (by decide) (by decide)).trans conn2
  have sample3 : q109.regs.rsi = sample := by
    change q109.regs.get .rsi = sample
    rw [r3 .rsi (by decide) (by decide),r2,r1]; rfl
  have low3 : q109.regs.r8 = low := by
    change q109.regs.get .r8 = low
    rw [r3 .r8 (by decide) (by decide),r2]; rfl
  obtain ⟨q148, adjustTrace, m4, p4, l4, adjusted4, old4, delta4, var4, r4, a4⟩ :=
    repeatedAdjust base s q109 e m3' p3 l3 conn3 sample3 low3 delay3
  have m4' : q148.mem = m81 := m4.trans m3'
  have imBase : memoryImage base m81 = bytes :=
    preserveImage e m59 minimumOffset low (by decide) (preserveImage e s.mem latestOffset sample (by decide) e.image)
  have im4 : memoryImage base q148.mem = bytes := m4' ▸ imBase
  obtain ⟨q185, varTrace, variance5, m5, p5, l5, r5, a5⟩ := weight4 base q148 im4 l4 p4
  have m5' : q185.mem = m81 := m5.trans m4'
  have variance5' : q185.regs.r8 = variance := by rw [variance5,var4,delta4]
  have conn5 : q185.regs.rdi = conn s := (r5 .rdi (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((r4 .rdi (by decide) (by decide) (by decide) (by decide) (by decide)).trans conn3)
  let q192 := store q185 (conn s + varianceOffset) variance (relativeAddress base 192)
  have storeVar : Fetched base q185 [writeAt base 185 (conn s + varianceOffset)] q192 := by
    have h := fetchedStore .r8 2280 185 (m5 ▸ im4) l5 p5 (by decide +kernel)
    change Fetched base q185 [writeAt base 185 (q185.regs.rdi + varianceOffset)]
      (store q185 (q185.regs.rdi + varianceOffset) q185.regs.r8 (relativeAddress base 192)) at h
    rwa [conn5, variance5'] at h
  have m6 : q192.mem = m192 := by change q185.mem.writeSize .q _ _ = _; rw [m5']
  have imVar : memoryImage base m192 = bytes := preserveImage e m81 varianceOffset variance (by decide) imBase
  obtain ⟨q229, smoothTrace, smooth7, m7, p7, l7, r7, a7⟩ :=
    weight8 base q192 (m6 ▸ imVar) l5 (by rfl)
  have m7' : q229.mem = m192 := m7.trans m6
  have smooth7' : q229.regs.r8 = smooth := by
    rw [smooth7]
    change weighted 3 7 (q185.regs.get .r10) (q185.regs.get .rsi) = _
    rw [r5 .r10 (by decide) (by decide) (by decide) (by decide) (by decide),
      r5 .rsi (by decide) (by decide) (by decide) (by decide) (by decide)]
    change weighted 3 7 q148.regs.r10 q148.regs.rsi = _
    rw [old4, adjusted4]
  have conn7 : q229.regs.rdi = conn s :=
    (r7 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans conn5
  let q236 := store q229 (conn s + smoothedOffset) smooth (relativeAddress base 236)
  have storeSmooth : Fetched base q229 [writeAt base 229 (conn s + smoothedOffset)] q236 := by
    have h := fetchedStore .r8 2272 229 (m7 ▸ (m6 ▸ imVar)) l7 p7 (by decide +kernel)
    change Fetched base q229 [writeAt base 229 (q229.regs.rdi + smoothedOffset)]
      (store q229 (q229.regs.rdi + smoothedOffset) q229.regs.r8 (relativeAddress base 236)) at h
    rwa [conn7, smooth7'] at h
  have m8 : q236.mem = m236 := by change q229.mem.writeSize .q _ _ = _; rw [m7']
  have im8 : memoryImage base q236.mem = bytes :=
    m8 ▸ preserveImage e m192 smoothedOffset smooth (by decide) imVar
  let q238 := cleared q236 (relativeAddress base 238)
  have clear : Fetched base q236 [pureAt base 236] q238 := by
    apply fetchedPure (s := q236) (i := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
      236 im8 l7 rfl (by decide +kernel)
    · rw [clearRax q236 l7]
      change cleared q236 (relativeAddress base 236 + BitVec.ofNat 64 2) = _
      rw [relativeNext]
    · rfl
  have keep (r : GPR) (ar : r ≠ .rax) (cr : r ≠ .rcx) (dr : r ≠ .rdx) (si : r ≠ .rsi)
      (e8 : r ≠ .r8) (e9 : r ≠ .r9) (e10 : r ≠ .r10) (e11 : r ≠ .r11) :
      q238.regs.get r = s.regs.get r := by
    have clearKeep : q238.regs.get r = q229.regs.get r := by
      change ({q236.regs with rax := 0}).get r = q229.regs.get r
      change (q229.regs.set .rax 0).get r = q229.regs.get r
      exact getSetOther _ _ _ _ ar
    rw [clearKeep,r7 r ar cr dr si e8 e10 e11]
    change q185.regs.get r = _
    rw [r5 r ar cr dr e8 e11,r4 r dr si e9 e10 e11,r3 r cr dr,r2,r1]
    simp (disch := assumption) only [getSetOther]
  have stack : q238.regs.rsp = s.regs.rsp :=
    keep .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have readReturn : q238.mem.readSize .q q238.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    have h : q238.mem = m236 := m8
    rw [stack,h]
    exact (readAfterInput (s := s) m192 _ smoothedOffset smooth (by decide) e.separateRet).trans
      ((readAfterInput (s := s) m81 _ varianceOffset variance (by decide) e.separateRet).trans
      ((readAfterInput (s := s) m59 _ minimumOffset low (by decide) e.separateRet).trans
        (readAfterInput (s := s) s.mem _ latestOffset sample (by decide) e.separateRet)))
  let final := {q238 with regs := q238.regs.set .rsp (s.regs.rsp + 8), rip := s.mem.readSize .q s.regs.rsp}
  have finish : Fetched base q238 [readAt base 238 s.regs.rsp] final := by
    apply fetchedOne (s := q238) (i := ⟨.ret, 1⟩) 238 im8 l7 rfl (by decide +kernel)
    · have validReturn : canonical (q238.mem.readSize .q q238.regs.rsp) = true := by
        rw [readReturn]
        exact e.returnAddress
      rw [ret q238 l7 validReturn, readReturn]
      change {q238 with regs := q238.regs.set .rsp (q238.regs.rsp + 8), rip := s.mem.readSize .q s.regs.rsp} = _
      rw [stack]
    · change (relativeAddress base 238, some (q238.regs.rsp, 8), none) = _
      rw [stack]
      rfl
  refine ⟨final, ?_, ?_, ?_, ?_⟩
  · have replay := fetchedJoin first (fetchedJoin minimum (fetchedJoin capTrace
      (fetchedJoin adjustTrace (fetchedJoin varTrace (fetchedJoin storeVar
      (fetchedJoin smoothTrace (fetchedJoin storeSmooth (fetchedJoin clear finish))))))))
    simpa [expectedTrace, later, List.append_assoc, pureAt, readAt, writeAt] using replay
  · rw [referenceMemory, laterEstimate _ _ _ _ _ _ later]
    change q236.mem = writeEstimate (fun m a v => m.writeSize .q a v) s.mem (conn s)
      (decide ((before s).first = unset)) _
    rw [m8]
    simp only [later, decide_false, writeEstimate, if_false, m236, m192, m81, m59]
    try rfl
  · refine ⟨rfl, rfl, rfl, ?_, l7, ?_⟩
    · intro r ar cr dr si e8 e9 e10 e11 sp
      change (q238.regs.set .rsp (s.regs.rsp + 8)).get r = _
      rw [getSetOther _ _ _ _ sp]
      exact keep r ar cr dr si e8 e9 e10 e11
    · have endAmbient : ambient final = ambient q229 := rfl
      exact endAmbient.trans (a7.trans (a5.trans (a4.trans (a3.trans (a2.trans a1)))))
  · unfold expectedTrace
    dsimp only
    rw [if_neg later]
    split <;> split <;> split <;> split <;> try split
    all_goals simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega

theorem contract : Contract := by
  intro base s e
  by_cases h : (before s).first = unset
  · exact initializes base s e h
  · exact repeats base s e h

theorem equal : Expected := by
  constructor <;> exact contract

#print axioms equal

end Quic.RTTSample.X86_64
