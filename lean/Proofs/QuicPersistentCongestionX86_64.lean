import Expected.QuicPersistentCongestionX86_64Baseline
import Proofs.QuicPersistentCongestionArithmetic

namespace Quic.PersistentCongestion.X86_64

open X86
open Quic.CCLost (Apart connectionSize relativeAddress)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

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

private theorem compare_carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

private theorem shiftImmediate (s : Cpu) (d : GPR) (k : ShiftKind) (cnt : BitVec 8) (n : Nat)
    (amount : Flags.shiftCount .q cnt = n) (live : s.ms = none) :
    step ⟨.shift k .q (.reg d) (.imm8 cnt), 4⟩ s =
      let a := s.regs.get d
      let v := match k with
        | .shl => a <<< n
        | .shr => a >>> n
        | .sar => Value.sar .q a n
      let new := if n = 0 then s else
        let (cfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let (afU, s) := s.undefBit
        s.setFlags (Flags.shiftFlags k .q a v n cfU ofU afU s.flags)
      move new d v (s.rip + 4#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, allOnes, amount]
  split <;> cases k <;> simp [live]

private theorem addMem (s : Cpu) (b d : GPR) (disp : Int) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.mem {base := some b, disp := disp}), 7⟩ s =
      let a := s.regs.get d
      let v := s.mem.readSize .q (s.regs.get b + (↑disp : Word))
      move (s.setFlags (Flags.add .q a v s.flags)) d (a + v) (s.rip + 7#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView, Value.trunc,
    Flags.addResult, Size.mask, allOnes]

private theorem moveReg (s : Cpu) (d a : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg a), 3⟩ s =
      move s d (s.regs.get a) (s.rip + 3#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc,
    Size.mask, allOnes, Value.writeView]

private theorem jumpSkip (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

private theorem jumpTake (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + (↑disp : Word)) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + (↑disp : Word)} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem moveImm32 (s : Cpu) (d : GPR) (v : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg d) (.imm v), n⟩ s =
      move s d (Value.trunc .d (↑v : Word)) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]
  rw [BitVec.and_assoc]
  rfl

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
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
private theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
private theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : Apart stack 8 output 8) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i hi j hj)

private theorem stableImage (base p value : Word) (m : Mem) (image : memoryImage base m = bytes)
    (apart : Apart base bytes.length p 8) : memoryImage base (m.writeSize .q p value) = bytes := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i bound j hj))

private theorem add_carry (a b : Word) (f : Flags) :
    (Flags.add .q a b f).cf = decide (carry a b) := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, carry]

private theorem shift_zero (a : Word) (f : Flags) (cu ou au : Bool) :
    (Flags.shiftFlags .shr .q a (a >>> (62 : Nat)) 62 cu ou au f).zf =
      ((a >>> (62 : Nat)) == 0) := by
  unfold Flags.shiftFlags
  simp [Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allOnes]

private theorem cmp_imm (s : Cpu) (d : GPR) (i : Int) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg d) (.imm i), 6⟩ s =
      compare s (s.regs.get d) (↑i : Word) (s.rip + 6#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]

private theorem cmp_span (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s =
      compare s s.regs.rax (s.mem.readSize .q s.regs.rsi) (s.rip + 3#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes, Regs.get]

private theorem add_regs (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.reg r), 3⟩ s =
      let a := s.regs.get d
      let b := s.regs.get r
      move (s.setFlags (Flags.add .q a b s.flags)) d (a + b) (s.rip + 3#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Value.writeView,
    Value.trunc, Size.mask, allOnes, Flags.addResult]

private theorem store_const (s : Cpu) (disp v : Int) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := disp}) (.imm v), 11⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.rdi + (↑disp : Word)) (↑v : Word),
              rip := s.rip + 11#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
    Value.trunc, Size.mask, allOnes]

private theorem store_rax (s : Cpu) (disp : Int) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := disp}) (.reg .rax), 7⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.rdi + (↑disp : Word)) s.regs.rax,
              rip := s.rip + 7#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
    Value.trunc, Size.mask, allOnes]

private theorem clear_status (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      let (af, next) := s.undefBit
      move (next.setFlags (Flags.logic .d 0 af s.flags)) .rax 0 (s.rip + 2#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Value.writeView,
    Value.trunc, Size.mask, allOnes, Regs.get, Cpu.undefBit]

private theorem flags_shift_df (k : ShiftKind) (a b : Word) (n : Nat) (x y z : Bool) (f : Flags) :
    (Flags.shiftFlags k .q a b n x y z f).df = f.df := by
  unfold Flags.shiftFlags
  split <;> rfl

private theorem flags_compare_df (a b : Word) (f : Flags) : (Flags.sub .q a b f).df = f.df := by
  simp [Flags.sub, Flags.fromResult]
private theorem flags_add_df (a b : Word) (f : Flags) : (Flags.add .q a b f).df = f.df := by
  simp [Flags.add, Flags.fromResult]
private theorem flags_logic_df (b : Word) (af : Bool) (f : Flags) :
    (Flags.logic .d b af f).df = f.df := by
  simp [Flags.logic, Flags.fromResult]

private def Remaining (base : Word) (initial current : Cpu) (budget : Nat)
    (path : List Nat) : Prop :=
  ∃ t, Fetched base current (path.map (eventAt .x86 (addresses base initial))) t ∧
    t.mem = referenceMemory initial ∧ NormalReturn initial t ∧ path.length ≤ budget

private theorem step_at {base : Word} {initial current : Cpu} {budget : Nat} {path : List Nat}
    (off : Nat) (instr : Instr) (decoded : decode (bytes.drop off) = some instr)
    (loaded : memoryImage base current.mem = bytes) (running : current.ms = none)
    (pc : current.rip = relativeAddress base off)
    (tail : Remaining base initial (step instr current) budget path)
    (observed : (observe current instr).2 = (eventAt .x86 (addresses base initial) off).2 := by
      first | rfl | simp [observe, eventAt, readOffset, writeOffset, addresses, conn,
        spanPtr, relativeAddress, Ea.addr, Ea.offset, BitVec.add_zero] <;> rfl) :
    Remaining base initial current (budget + 1) (off :: path) := by
  have offBound : off < 2^64 := by
    by_cases h : off < bytes.length
    · change off < 108 at h
      omega
    · have empty : bytes.drop off = [] := List.drop_eq_nil_of_le (by omega)
      rw [empty] at decoded
      contradiction
  have fetched : fetch base current = some instr := by
    unfold fetch
    rw [loaded, pc]
    have cancel : relativeAddress base off - base = BitVec.ofNat 64 off := by
      unfold relativeAddress
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offBound]
    exact decoded
  obtain ⟨t, later, memory, returned, bounded⟩ := tail
  have event : observe current instr = eventAt .x86 (addresses base initial) off := Prod.ext pc observed
  refine ⟨t, ?_, memory, returned, Nat.succ_le_succ bounded⟩
  change Fetched _ _ (eventAt .x86 (addresses base initial) off :: _) _
  rw [← event]
  exact Fetched.next running fetched later

private def stage (s : Cpu) (base : Word) (site : Nat) (rax rdx : Word)
    (flags : Flags) (memory : Mem) (oracle : Oracle) : Cpu :=
  { s with rip := relativeAddress base site, regs := {s.regs with rax, rdx}, flags,
           mem := memory, oracle }

private theorem addr_add (base : Word) (site off : Nat) :
    relativeAddress base site + BitVec.ofNat 64 off = relativeAddress base (site + off) := by
  simp [relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem normalize_rax (s : Cpu) (base : Word) (site off : Nat) (a d v : Word)
    (flags : Flags) (m : Mem) (o : Oracle) :
    move (stage s base site a d flags m o) .rax v (relativeAddress base site + BitVec.ofNat 64 off) =
      stage s base (site+off) v d flags m o := by
  rw [addr_add]
  rfl

private theorem normalize_rdx (s : Cpu) (base : Word) (site off : Nat) (a d v : Word)
    (flags : Flags) (m : Mem) (o : Oracle) :
    move (stage s base site a d flags m o) .rdx v (relativeAddress base site + BitVec.ofNat 64 off) =
      stage s base (site+off) a v flags m o := by
  rw [addr_add]
  rfl

private theorem code_apart_field {base : Word} {s : Cpu} (e : Entry base s)
    (off : Nat) (bound : off + 8 ≤ connectionSize) :
    Apart base bytes.length (conn s + BitVec.ofNat 64 off) 8 := by
  intro i hi j hj equal
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  exact e.separateCode (off + j) (by omega) i hi equal.symm

private theorem return_apart_field {base : Word} {s : Cpu} (e : Entry base s)
    (off : Nat) (bound : off + 8 ≤ connectionSize) :
    Apart s.regs.rsp 8 (conn s + BitVec.ofNat 64 off) 8 := by
  intro i hi j hj equal
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  exact e.separateRet (off + j) (by omega) i hi equal.symm

private theorem finish {base : Word} {s : Cpu} {a d : Word} {flags : Flags} {m : Mem}
    {o : Oracle} (e : Entry base s) (memory : m = referenceMemory s)
    (retSlot : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp)
    (image : memoryImage base m = bytes) (df : flags.df = s.flags.df) (budget : Nat) :
    Remaining base s (stage s base 105 a d flags m o) (budget + 2) [105,107] := by
  refine step_at 105 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide +kernel) image e.running
    rfl ?_
  rw [clear_status (stage s base 105 a d flags m o) e.running]
  let afterXor := stage s base 107 0 d (Flags.logic .d 0 o.draw.1 flags) m o.draw.2
  change Remaining base s (move ((stage s base 105 a d flags m o).undefBit.2.setFlags
    (Flags.logic .d 0 o.draw.1 flags)) .rax 0 (relativeAddress base 105 + 2#64)) (budget + 1) _
  have next : relativeAddress base 105 + 2#64 = relativeAddress base 107 := by
    simp [relativeAddress, BitVec.add_assoc]
  rw [next]
  change Remaining base s afterXor (budget+1) _
  refine step_at 107 ⟨.ret, 1⟩ (by decide +kernel) image e.running rfl ?_
  have target : canonical (afterXor.mem.readSize .q afterXor.regs.rsp) = true := by
    change canonical (m.readSize .q s.regs.rsp) = true
    rw [retSlot]
    exact e.returnAddress
  rw [ret afterXor e.running target]
  refine ⟨_, Fetched.done _, memory, ?_, Nat.zero_le _⟩
  refine ⟨retSlot, e.running, rfl, ?_⟩
  simp [afterXor, stage, flags_logic_df, df]

private def shiftFlagsAt (k : ShiftKind) (value result : Word) (count : Nat)
    (o : Oracle) (flags : Flags) : Flags :=
  Flags.shiftFlags k .q value result count o.draw.1 o.draw.2.draw.1 o.draw.2.draw.2.draw.1 flags

private def afterShift (o : Oracle) : Oracle := o.draw.2.draw.2.draw.2

private theorem shr_guard (s : Cpu) (base : Word) (site : Nat) (a d : Word)
    (f : Flags) (m : Mem) (o : Oracle) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rdx) (.imm8 62), 4⟩ (stage s base site a d f m o) =
      stage s base (site+4) a (d >>> 62) (shiftFlagsAt .shr d (d >>> 62) 62 o f) m (afterShift o) := by
  rw [shiftImmediate (stage s base site a d f m o) .rdx .shr 62 62 (by decide) live]
  change move _ .rdx _ (relativeAddress base site + 4#64) = _
  rw [show relativeAddress base site + 4#64 = relativeAddress base (site+4) from addr_add base site 4]
  rfl

private theorem shl_scale (s : Cpu) (base : Word) (site : Nat) (a d : Word)
    (f : Flags) (m : Mem) (o : Oracle) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩ (stage s base site a d f m o) =
      stage s base (site+4) (a <<< 2) d (shiftFlagsAt .shl a (a <<< 2) 2 o f) m (afterShift o) := by
  rw [shiftImmediate (stage s base site a d f m o) .rax .shl 2 2 (by decide) live]
  change move _ .rax _ (relativeAddress base site + 4#64) = _
  rw [show relativeAddress base site + 4#64 = relativeAddress base (site+4) from addr_add base site 4]
  rfl

private theorem stage_jump {s : Cpu} {base : Word} {site dest : Nat}
    {a d : Word} {f : Flags} {m : Mem} {o : Oracle}
    (cc : Cc) (disp : Int) (running : s.ms = none)
    (test : cc.eval f = true)
    (offset : (BitVec.ofNat 64 site + 2#64 + (↑disp : Word)) = BitVec.ofNat 64 dest)
    (canonicalDest : canonical (relativeAddress base dest) = true) :
    step ⟨.jcc cc disp, 2⟩ (stage s base site a d f m o) = stage s base dest a d f m o := by
  have jump : relativeAddress base site + 2#64 + (↑disp : Word) =
      relativeAddress base dest := by
    unfold relativeAddress
    rw [BitVec.add_assoc, BitVec.add_assoc] at *
    exact congrArg (fun x : Word => base + x) offset
  have target : canonical ((stage s base site a d f m o).rip + 2#64 + (↑disp : Word)) = true := by
    change canonical (relativeAddress base site + 2#64 + (↑disp : Word)) = true
    rwa [jump]
  rw [jumpTake (stage s base site a d f m o) cc disp running test target]
  change { (stage s base site a d f m o) with rip := relativeAddress base site + 2#64 + (↑disp : Word) } = _
  rw [jump]
  rfl

private theorem stage_skip {s : Cpu} {base : Word} {site : Nat}
    {a d : Word} {f : Flags} {m : Mem} {o : Oracle}
    (cc : Cc) (disp : Int) (running : s.ms = none) (test : cc.eval f = false) :
    step ⟨.jcc cc disp, 2⟩ (stage s base site a d f m o) = stage s base (site+2) a d f m o := by
  rw [jumpSkip (stage s base site a d f m o) cc disp running test]
  change { (stage s base site a d f m o) with rip := relativeAddress base site + 2#64} = _
  rw [show relativeAddress base site + 2#64 = relativeAddress base (site+2) from addr_add base site 2]
  rfl

set_option maxHeartbeats 16000000 in
theorem observes : ObservedExecution := by
  intro base s e
  let variance := (before s).variance
  let smooth := (before s).smoothedRTT
  let delay := (before s).maxAckDelay
  let latest := (before s).latestRTT
  let span := s.mem.readSize .q (spanPtr s)
  let scaled := variance <<< 2
  let jitter := if 1000 ≤ scaled.toNat then scaled else (1000 : Word)
  let firstSum := jitter + smooth
  let pto := firstSum + delay
  let twice := pto + pto
  let elapsed := twice + pto
  let o1 := afterShift s.oracle
  let o2 := afterShift o1
  let f1 := shiftFlagsAt .shr variance (variance >>> 62) 62 s.oracle s.flags
  let f2 := shiftFlagsAt .shl variance scaled 2 o1 f1
  let floorFlags := Flags.sub .q scaled 1000 f2
  let f3 := Flags.add .q jitter smooth floorFlags
  let f4 := Flags.add .q firstSum delay f3
  let f5 := Flags.add .q pto pto f4
  let f6 := Flags.add .q twice pto f5
  let f7 := Flags.sub .q elapsed span f6
  have df1 : f1.df = s.flags.df := flags_shift_df _ _ _ _ _ _ _ _
  have df2 : f2.df = s.flags.df := (flags_shift_df _ _ _ _ _ _ _ _).trans df1
  have jumpTarget : canonical (relativeAddress base 105) = true := e.canonicalCode 105 (by decide)
  have unchanged (rejects : decide ((before s).duration < span.toNat) = false) :
      s.mem = referenceMemory s := by simp [referenceMemory, span, decide_eq_false_iff_not.mp rejects]
  suffices replay : Remaining base s s 25 (sites .x86 (controls (before s) span)) by
    simpa only [Remaining, observations, trace, List.length_map] using replay
  let pathControl := controls (before s) span
  change Remaining base s s 25 (sites .x86 pathControl)
  simp only [sites]
  refine step_at 0 ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := ((0x8e8 : Int) : Word)}), 7⟩ (by decide +kernel) e.image e.running (by simpa [relativeAddress] using e.rip) ?_
  conv =>
    arg 3
    rw [loadWord s .rax .rdi 0x8e8 7 e.running, e.rip]
  change Remaining base s (move s .rax variance (base + 7#64)) 24 _
  change Remaining base s (stage s base 7 variance s.regs.rdx s.flags s.mem s.oracle) 24 _
  refine step_at 7 ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [moveReg (stage s base 7 variance s.regs.rdx s.flags s.mem s.oracle) .rdx .rax e.running]
  change Remaining base s (move (stage s base 7 variance s.regs.rdx s.flags s.mem s.oracle) .rdx
    variance (relativeAddress base 7 + BitVec.ofNat 64 3)) 23 _
  rw [normalize_rdx]
  refine step_at 10 ⟨.shift .shr .q (.reg .rdx) (.imm8 62), 4⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [shr_guard _ _ _ _ _ _ _ _ e.running]
  change Remaining base s (stage s base 14 variance (variance >>> 62) f1 s.mem o1) 22 _
  refine step_at 14 ⟨.jcc .ne ((89 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  have zf1 : f1.zf = ((variance >>> 62) == 0) := shift_zero _ _ _ _ _
  by_cases varianceFits : (before s).variance >>> 62 = 0
  case neg =>
    have noFit : pathControl.fitVariance = false := decide_eq_false varianceFits
    simp only [noFit, Bool.false_eq_true, if_false, List.nil_append]
    have taken : Cc.eval .ne f1 = true := by simp [Cc.eval, zf1, show variance >>> 62 ≠ 0#64 from varianceFits]
    rw [stage_jump (site := 14) (dest := 105) .ne 89 e.running taken (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image df1 19
    have h := arithmetic span (before s)
    have missing : ¬ (before s).variance >>> 62 = 0 := varianceFits
    simpa only [exceedsChecked, if_neg missing] using h.symm
  have fit : pathControl.fitVariance = true := decide_eq_true varianceFits
  simp only [fit, if_true, List.cons_append, List.nil_append]
  have skip : Cc.eval .ne f1 = false := by simp [Cc.eval, zf1, show variance >>> 62 = 0#64 from varianceFits]
  rw [stage_skip (site := 14) .ne 89 e.running skip]
  have checked : (if carry jitter smooth then false else if carry firstSum delay then false else
      if carry pto pto then false else if carry twice pto then false
      else decide (elapsed.toNat < span.toNat)) = decide ((before s).duration < span.toNat) := by
    have fits : (before s).variance >>> 62 = 0 := varianceFits
    simpa only [exceedsChecked, if_pos fits] using arithmetic span (before s)
  refine step_at 16 ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [shl_scale _ _ _ _ _ _ _ _ e.running]
  rw [show variance >>> 62 = 0#64 from varianceFits]
  change Remaining base s (stage s base 20 scaled 0 f2 s.mem o2) 20 _
  refine step_at 20 ⟨.bin .cmp .q (.reg .rax) (.imm ((1000 : Int) : Word)), 6⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [cmp_imm (stage s base 20 scaled 0 f2 s.mem o2) .rax 1000 e.running]
  have next : relativeAddress base 20 + 6#64 = relativeAddress base 26 := addr_add base 20 6
  change Remaining base s (compare (stage s base 20 scaled 0 f2 s.mem o2) scaled 1000
    (relativeAddress base 20 + 6#64)) 19 _
  rw [next]
  change Remaining base s (stage s base 26 scaled 0 floorFlags s.mem o2) 19 _
  refine step_at 26 ⟨.jcc .ae ((5 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  have floorCarry : floorFlags.cf = decide (scaled.toNat < 1000) := compare_carry _ _ _
  have afterFloor (path : List Nat) :
      Remaining base s (stage s base 33 jitter 0 floorFlags s.mem o2) 17 path →
      Remaining base s (step ⟨.jcc .ae ((5 : Int) : Word), 2⟩ (stage s base 26 scaled 0 floorFlags s.mem o2)) 18
        ((if pathControl.aboveVarianceFloor then [] else [28]) ++ path) := by
    intro rest
    by_cases large : 1000 ≤ scaled.toNat
    · have condition : Cc.eval .ae floorFlags = true := by
        simp [Cc.eval, floorCarry, Nat.not_lt_of_ge large]
      rw [stage_jump (site := 26) (dest := 33) .ae 5 e.running condition (by decide) (e.canonicalCode 33 (by decide))]
      obtain ⟨t, fetched, memory, returned, bounded⟩ := rest
      simp only [jitter, if_pos large] at fetched
      have above : pathControl.aboveVarianceFloor = true := decide_eq_true large
      rw [if_pos above]
      exact ⟨t, fetched, memory, returned, Nat.le_trans bounded (by decide)⟩
    · have condition : Cc.eval .ae floorFlags = false := by simp [Cc.eval, floorCarry, Nat.lt_of_not_ge large]
      rw [stage_skip (site := 26) .ae 5 e.running condition]
      have above : pathControl.aboveVarianceFloor = false := decide_eq_false large
      simp only [above, Bool.false_eq_true, if_false]
      refine step_at 28 ⟨.mov .d (.reg .rax) (.imm ((1000 : Int) : Word)), 5⟩ (by decide +kernel) e.image e.running rfl ?_
      rw [moveImm32 (stage s base 28 scaled 0 floorFlags s.mem o2) .rax 1000 5 e.running]
      change Remaining base s (move (stage s base 28 scaled 0 floorFlags s.mem o2) .rax 1000
        (relativeAddress base 28 + BitVec.ofNat 64 5)) 17 _
      rw [normalize_rax]
      simpa only [jitter, if_neg large] using rest
  change Remaining base s _ 18 ((((if pathControl.aboveVarianceFloor then [] else [28]) ++ [33,40]) ++ _) ++ [105,107])
  simp only [List.append_assoc]
  apply afterFloor
  refine step_at 33 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := ((0x8e0 : Int) : Word)}), 7⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [addMem (stage s base 33 jitter 0 floorFlags s.mem o2) .rdi .rax 0x8e0 e.running]
  change Remaining base s (move (stage s base 33 jitter 0 f3 s.mem o2) .rax
    (jitter + smooth) (relativeAddress base 33 + BitVec.ofNat 64 7)) 16 _
  rw [normalize_rax]
  refine step_at 40 ⟨.jcc .b ((63 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  by_cases over1 : carry jitter smooth
  · have noAdd : pathControl.firstAddFits = false := by
      change (!decide (unsignedOverflow jitter smooth)) = false
      simp only [decide_eq_true (show unsignedOverflow jitter smooth from over1), Bool.not_true]
    simp only [noAdd, Bool.false_eq_true, if_false, List.nil_append]
    have c : Cc.eval .b (Flags.add .q jitter smooth floorFlags) = true := by
      simp only [Cc.eval, add_carry, decide_eq_true over1]
    rw [stage_jump (site := 40) (dest := 105) .b 63 e.running c (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image (by simp only [f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 13
    simpa only [if_pos over1] using checked.symm
  have c1 : Cc.eval .b (Flags.add .q jitter smooth floorFlags) = false := by
    simp only [Cc.eval, add_carry, decide_eq_false over1]
  rw [stage_skip (site := 40) .b 63 e.running c1]
  rw [if_neg over1] at checked
  have addFits1 : pathControl.firstAddFits = true := by
    change (!decide (unsignedOverflow jitter smooth)) = true
    simp only [decide_eq_false (show ¬ unsignedOverflow jitter smooth from over1), Bool.not_false]
  simp only [addFits1, if_true, List.cons_append, List.nil_append]
  refine step_at 42 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := ((0x830 : Int) : Word)}), 7⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [addMem (stage s base 42 firstSum 0 f3 s.mem o2) .rdi .rax 0x830 e.running]
  change Remaining base s (move (stage s base 42 firstSum 0 f4 s.mem o2) .rax
    (firstSum + delay) (relativeAddress base 42 + BitVec.ofNat 64 7)) 14 _
  rw [normalize_rax]
  refine step_at 49 ⟨.jcc .b ((54 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  by_cases over2 : carry firstSum delay
  · have noAdd : pathControl.secondAddFits = false := by
      change (!decide (unsignedOverflow firstSum delay)) = false
      simp only [decide_eq_true (show unsignedOverflow firstSum delay from over2), Bool.not_true]
    simp only [noAdd, Bool.false_eq_true, if_false, List.nil_append]
    have c : Cc.eval .b (Flags.add .q firstSum delay f3) = true := by
      simp only [Cc.eval, add_carry, decide_eq_true over2]
    rw [stage_jump (site := 49) (dest := 105) .b 54 e.running c (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image (by simp only [f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 11
    simpa only [if_pos over2] using checked.symm
  have c2 : Cc.eval .b (Flags.add .q firstSum delay f3) = false := by
    simp only [Cc.eval, add_carry, decide_eq_false over2]
  rw [stage_skip (site := 49) .b 54 e.running c2]
  rw [if_neg over2] at checked
  have addFits2 : pathControl.secondAddFits = true := by
    change (!decide (unsignedOverflow firstSum delay)) = true
    simp only [decide_eq_false (show ¬ unsignedOverflow firstSum delay from over2), Bool.not_false]
  simp only [addFits2, if_true, List.cons_append, List.nil_append]
  refine step_at 51 ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [moveReg (stage s base 51 pto 0 f4 s.mem o2) .rdx .rax e.running]
  change Remaining base s (move (stage s base 51 pto 0 f4 s.mem o2) .rdx
    pto (relativeAddress base 51 + BitVec.ofNat 64 3)) 12 _
  rw [normalize_rdx]
  refine step_at 54 ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [add_regs (stage s base 54 pto pto f4 s.mem o2) .rax .rax e.running]
  change Remaining base s (move (stage s base 54 pto pto f5 s.mem o2) .rax
    (pto + pto) (relativeAddress base 54 + BitVec.ofNat 64 3)) 11 _
  rw [normalize_rax]
  refine step_at 57 ⟨.jcc .b ((46 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  by_cases over3 : carry pto pto
  · have noAdd : pathControl.doubleFits = false := by
      change (!decide (unsignedOverflow pto pto)) = false
      simp only [decide_eq_true (show unsignedOverflow pto pto from over3), Bool.not_true]
    simp only [noAdd, Bool.false_eq_true, if_false, List.nil_append]
    have c : Cc.eval .b (Flags.add .q pto pto f4) = true := by
      simp only [Cc.eval, add_carry, decide_eq_true over3]
    rw [stage_jump (site := 57) (dest := 105) .b 46 e.running c (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image (by simp only [f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 8
    simpa only [if_pos over3] using checked.symm
  have c3 : Cc.eval .b (Flags.add .q pto pto f4) = false := by
    simp only [Cc.eval, add_carry, decide_eq_false over3]
  rw [stage_skip (site := 57) .b 46 e.running c3]
  rw [if_neg over3] at checked
  have addFits3 : pathControl.doubleFits = true := by
    change (!decide (unsignedOverflow pto pto)) = true
    simp only [decide_eq_false (show ¬ unsignedOverflow pto pto from over3), Bool.not_false]
  simp only [addFits3, if_true, List.cons_append, List.nil_append]
  refine step_at 59 ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [add_regs (stage s base 59 twice pto f5 s.mem o2) .rax .rdx e.running]
  change Remaining base s (move (stage s base 59 twice pto f6 s.mem o2) .rax
    (twice + pto) (relativeAddress base 59 + BitVec.ofNat 64 3)) 9 _
  rw [normalize_rax]
  refine step_at 62 ⟨.jcc .b ((41 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  by_cases over4 : carry twice pto
  · have noAdd : pathControl.tripleFits = false := by
      change (!decide (unsignedOverflow twice pto)) = false
      simp only [decide_eq_true (show unsignedOverflow twice pto from over4), Bool.not_true]
    simp only [noAdd, Bool.false_eq_true, if_false, List.nil_append]
    have c : Cc.eval .b (Flags.add .q twice pto f5) = true := by
      simp only [Cc.eval, add_carry, decide_eq_true over4]
    rw [stage_jump (site := 62) (dest := 105) .b 41 e.running c (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image (by simp only [f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 6
    simpa only [if_pos over4] using checked.symm
  have c4 : Cc.eval .b (Flags.add .q twice pto f5) = false := by
    simp only [Cc.eval, add_carry, decide_eq_false over4]
  rw [stage_skip (site := 62) .b 41 e.running c4]
  rw [if_neg over4] at checked
  have addFits4 : pathControl.tripleFits = true := by
    change (!decide (unsignedOverflow twice pto)) = true
    simp only [decide_eq_false (show ¬ unsignedOverflow twice pto from over4), Bool.not_false]
  simp only [addFits4, if_true, List.cons_append, List.nil_append]
  refine step_at 64 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [cmp_span (stage s base 64 elapsed pto f6 s.mem o2) e.running]
  have nextCmp : relativeAddress base 64 + 3#64 = relativeAddress base 67 := addr_add base 64 3
  change Remaining base s (compare (stage s base 64 elapsed pto f6 s.mem o2) elapsed span
    (relativeAddress base 64 + 3#64)) 7 _
  rw [nextCmp]
  change Remaining base s (stage s base 67 elapsed pto f7 s.mem o2) 7 _
  refine step_at 67 ⟨.jcc .ae ((36 : Int) : Word), 2⟩ (by decide +kernel) e.image e.running rfl ?_
  have comparison : f7.cf = decide (elapsed.toNat < span.toNat) := compare_carry _ _ _
  by_cases greater : elapsed.toNat < span.toNat
  case neg =>
    have short : pathControl.aboveDuration = false := decide_eq_false greater
    simp only [short, Bool.false_eq_true, if_false, List.nil_append]
    have reject : Cc.eval .ae f7 = true := by simp [Cc.eval, comparison, greater]
    rw [stage_jump (site := 67) (dest := 105) .ae 36 e.running reject (by decide) jumpTarget]
    apply finish e (unchanged ?_) rfl e.image (by simp only [f7, f6, f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 4
    simpa only [decide_eq_false greater] using checked.symm
  have accept : Cc.eval .ae f7 = false := by simp [Cc.eval, comparison, greater]
  rw [stage_skip (site := 67) .ae 36 e.running accept]
  have longer : pathControl.aboveDuration = true := decide_eq_true greater
  simp only [longer, if_true, List.cons_append]
  refine step_at 69 ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := ((0x8d0 : Int) : Word)}), 7⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [loadWord (stage s base 69 elapsed pto f7 s.mem o2) .rax .rdi 0x8d0 7 e.running]
  change Remaining base s (move (stage s base 69 elapsed pto f7 s.mem o2) .rax
    latest (relativeAddress base 69 + BitVec.ofNat 64 7)) 5 _
  rw [normalize_rax]
  refine step_at 76 ⟨.mov .q (.mem {base := some .rdi, disp := ((0x8b8 : Int) : Word)}) (.imm ((2400 : Int) : Word)), 11⟩ (by decide +kernel) e.image e.running rfl ?_
  rw [store_const (stage s base 76 latest pto f7 s.mem o2) 0x8b8 2400 e.running]
  let m1 := s.mem.writeSize .q (conn s + 0x8b8) 2400
  have image1 : memoryImage base m1 = bytes :=
    stableImage base (conn s + 0x8b8) 2400 s.mem e.image (code_apart_field e 0x8b8 (by decide))
  have frame1 : m1.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    output_preserves_return s.mem (conn s + 0x8b8) s.regs.rsp 2400 (return_apart_field e 0x8b8 (by decide))
  have ret1 : m1.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := frame1.trans rfl
  have next1 : relativeAddress base 76 + 11#64 = relativeAddress base 87 := addr_add base 76 11
  change Remaining base s ({ (stage s base 76 latest pto f7 s.mem o2) with mem := m1, rip := relativeAddress base 76 + 11#64 }) 4 _
  rw [next1]
  change Remaining base s (stage s base 87 latest pto f7 m1 o2) 4 _
  refine step_at 87 ⟨.mov .q (.mem {base := some .rdi, disp := ((0x8c8 : Int) : Word)}) (.imm ((0 : Int) : Word)), 11⟩ (by decide +kernel) image1 e.running rfl ?_
  rw [store_const (stage s base 87 latest pto f7 m1 o2) 0x8c8 0 e.running]
  let m2 := m1.writeSize .q (conn s + 0x8c8) 0
  have image2 : memoryImage base m2 = bytes :=
    stableImage base (conn s + 0x8c8) 0 m1 image1 (code_apart_field e 0x8c8 (by decide))
  have frame2 : m2.readSize .q s.regs.rsp = m1.readSize .q s.regs.rsp :=
    output_preserves_return m1 (conn s + 0x8c8) s.regs.rsp 0 (return_apart_field e 0x8c8 (by decide))
  have ret2 : m2.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := frame2.trans ret1
  have next2 : relativeAddress base 87 + 11#64 = relativeAddress base 98 := addr_add base 87 11
  change Remaining base s ({ (stage s base 87 latest pto f7 m1 o2) with mem := m2, rip := relativeAddress base 87 + 11#64 }) 3 _
  rw [next2]
  change Remaining base s (stage s base 98 latest pto f7 m2 o2) 3 _
  refine step_at 98 ⟨.mov .q (.mem {base := some .rdi, disp := ((0x8d8 : Int) : Word)}) (.reg .rax), 7⟩ (by decide +kernel) image2 e.running rfl ?_
  rw [store_rax (stage s base 98 latest pto f7 m2 o2) 0x8d8 e.running]
  let m3 := m2.writeSize .q (conn s + 0x8d8) latest
  have image3 : memoryImage base m3 = bytes :=
    stableImage base (conn s + 0x8d8) latest m2 image2 (code_apart_field e 0x8d8 (by decide))
  have frame3 : m3.readSize .q s.regs.rsp = m2.readSize .q s.regs.rsp :=
    output_preserves_return m2 (conn s + 0x8d8) s.regs.rsp latest (return_apart_field e 0x8d8 (by decide))
  have ret3 : m3.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := frame3.trans ret2
  have next3 : relativeAddress base 98 + 7#64 = relativeAddress base 105 := addr_add base 98 7
  change Remaining base s ({ (stage s base 98 latest pto f7 m2 o2) with mem := m3, rip := relativeAddress base 98 + 7#64 }) 2 _
  rw [next3]
  change Remaining base s (stage s base 105 latest pto f7 m3 o2) 2 _
  apply finish e ?_ ret3 image3 (by simp only [f7, f6, f5, f4, f3, floorFlags, flags_add_df, flags_compare_df, df2]) 0
  have longer : (before s).duration < (s.mem.readSize .q (spanPtr s)).toNat := by
    rw [decide_eq_true greater] at checked
    exact decide_eq_true_eq.mp checked.symm
  simp [m3, m2, m1, latest, referenceMemory, longer]

theorem executes : ExecutionExpected := by
  intro base s entry
  obtain ⟨t, run, memory, abi, bound⟩ := observes base s entry
  exact ⟨t, observations base s, run, memory, abi, bound⟩

theorem byte_frame : Baseline.X86Frame := by
  intro base s t _ memory addr unaffected
  rw [memory, referenceMemory]
  split
  · rw [writeOutput_frame _ _ _ _ (fun i hi equal => unaffected.2.2 ⟨i,hi,equal⟩),
      writeOutput_frame _ _ _ _ (fun i hi equal => unaffected.2.1 ⟨i,hi,equal⟩),
      writeOutput_frame _ _ _ _ (fun i hi equal => unaffected.1 ⟨i,hi,equal⟩)]
  · rfl

end Quic.PersistentCongestion.X86_64
