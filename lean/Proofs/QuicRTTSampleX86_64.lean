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

end Quic.RTTSample.X86_64
