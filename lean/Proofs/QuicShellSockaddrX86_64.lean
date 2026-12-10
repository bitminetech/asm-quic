import Expected.QuicShellSockaddrX86_64
import Std.Tactic.BVDecide

namespace Quic.ShellSockaddr.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

private def operand (base : GPR) (off : Int := 0) : Operand :=
  .mem { base := some base, disp := off }

private def clear (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  { s with regs := s.regs.set .rax 0, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2 }

private theorem step_clear (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private def rot (s : Cpu) : Cpu :=
  let a := s.regs.rcx &&& 0xffff
  let value := ((a <<< 8) ||| (a >>> 8)) &&& 0xffff
  let (ofl, s) := s.undefBit
  { s with
    regs := s.regs.set .rcx ((s.regs.rcx &&& 0xffffffffffff0000) ||| value),
    flags := Flags.rotFlags .rol .w a value 8 8 ofl s.flags, rip := s.rip + 4 }

private theorem step_rot (s : Cpu) (live : s.ms = none) :
    step ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩ s = rot s := by
  simp [rot, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set,
    Value.trunc, Value.writeView, Size.mask, Flags.rotMasked, Flags.rotReduced, Flags.rotResult,
    BitVec.and_assoc]

private theorem step_store (s : Cpu) (size : Size) (r p : GPR) (off : Int) (n : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (operand p off) (.reg r), n⟩ s =
      { s with
        mem := s.mem.writeSize size (s.regs.get p + (↑off : Address))
          (Value.trunc size (s.regs.get r)), rip := s.rip + BitVec.ofNat 64 n } := by
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

private theorem step_imm (s : Cpu) (size : Size) (p : GPR) (off : Int) (v : Address) (n : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (operand p off) (.imm v), n⟩ s =
      { s with
        mem := s.mem.writeSize size (s.regs.get p + (↑off : Address))
          (Value.trunc size v), rip := s.rip + BitVec.ofNat 64 n } := by
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

private theorem step_load (s : Cpu) (size : Size) (r p : GPR) (off : Int) (n : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (.reg r) (operand p off), n⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView size (s.regs.get r)
          (s.mem.readSize size (s.regs.get p + (↑off : Address)))), rip := s.rip + BitVec.ofNat 64 n } := by
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset]

private theorem step_cmp (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (operand .rdi) (.imm 6), 4⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q s.regs.rdi) 6 s.flags,
        rip := s.rip + 4 } := by
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, show ((0 : Int) : Address) = 0#64 from rfl]

private theorem step_branch (s : Cpu) (d : Address) (live : s.ms = none)
    (target : canonical (s.rip + 2 + d) = true) :
    step ⟨.jcc .e d, 2⟩ s =
      { s with rip := if s.flags.zf then s.rip + 2 + d else s.rip + 2 } := by
  change canonical (s.rip + 2#64 + d) = true at target
  cases z : s.flags.zf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cc.eval, target, Cpu.setRip, z]

private theorem step_ret (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private def ChangeAllowed (s : Cpu) (p : Address) :=
  Within (buffers s).output 32 p ∨ Within (buffers s).length 8 p

private def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ p, ¬ChangeAllowed s p → m.read p = s.mem.read p

private theorem frame0 (s : Cpu) : Frame s s.mem := fun _ _ => rfl

private theorem within_slice {p : Address} {off n i total : Nat} (hi : i < n)
    (fit : off + n ≤ total) : Within p total (p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  refine ⟨off+i, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem writeN_frame (m : Mem) (base address value : Address) (n : Nat)
    (outside : ¬ Within base n address) : (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by
      intro h
      apply outside
      exact ⟨0, by omega, h.trans (BitVec.add_zero _).symm⟩
    have ht : ¬ Within (base + 1) n address := by
      rintro ⟨i, hi, h⟩
      apply outside
      refine ⟨1+i, by omega, h.trans ?_⟩
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    simp only [Mem.writeN]
    rw [ih _ _ _ ht, Mem.read_write_ne _ _ _ _ h0]

private theorem frame_store {s : Cpu} {m : Mem} (h : Frame s m)
    (p v : Address) (size : Size) (grant : ∀ q, Within p size.bytes q → ChangeAllowed s q) :
    Frame s (m.writeSize size p v) := by
  intro q outside
  exact (writeN_frame m p q v size.bytes (fun inside => outside (grant q inside))).trans (h q outside)

private theorem frame_output {s : Cpu} {m : Mem} (h : Frame s m)
    (off : Nat) (value : Address) (size : Size) (fit : off+size.bytes ≤ 32) :
    Frame s (m.writeSize size ((buffers s).output + BitVec.ofNat 64 off) value) := by
  apply frame_store h
  rintro q ⟨i, hi, rfl⟩
  exact Or.inl (within_slice hi fit)

private theorem frame_length {s : Cpu} {m : Mem} (h : Frame s m) (value : Address) :
    Frame s (m.writeSize .q (buffers s).length value) :=
  frame_store h _ _ _ (fun _ h => Or.inr h)

private theorem unchanged {s : Cpu} {m : Mem} (h : Frame s m) (size : Size) (p : Address)
    (disjoint : ∀ q, Within p size.bytes q → ¬ChangeAllowed s q) :
    m.readSize size p = s.mem.readSize size p := by
  apply Mem.readN_congr
  exact fun i hi => h _ (disjoint _ ⟨i, hi, rfl⟩)

private theorem input_unchanged {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) (size : Size) (off : Nat) (fit : off+size.bytes ≤ 32) :
    m.readSize size ((buffers s).input + BitVec.ofNat 64 off) =
    s.mem.readSize size ((buffers s).input + BitVec.ofNat 64 off) := by
  apply unchanged h
  rintro q ⟨i, hi, rfl⟩ touch
  have hin := within_slice (p := (buffers s).input) hi fit
  exact touch.elim (fun hout => entry.extents.outputInput _ hout hin)
    (fun hlen => entry.extents.lengthInput _ hlen hin)

private theorem stack_unchanged {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply unchanged h
  exact fun q hr touch => touch.elim (fun hout => entry.outputStack q hout hr)
    (fun hlen => entry.lengthStack q hlen hr)

private theorem memory_image {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) : image os base m = bytes os := by
  rw [← entry.image]
  unfold image
  apply List.map_congr_left
  intro i hi
  have inside : Within base (bytes os).length (base + BitVec.ofNat 64 i) :=
    ⟨i, List.mem_range.mp hi, rfl⟩
  rw [h _ (fun touch => touch.elim (fun hout => entry.extents.outputCode _ hout inside)
    (fun hlen => entry.extents.lengthCode _ hlen inside))]

private theorem fetchedAt {os base family s t u v trace i event}
    (entry : Entry os base family s) (offset : Nat) (bound : offset < (bytes os).length)
    (frame : Frame s t.mem) (live : t.ms = none) (pc : t.rip = base + BitVec.ofNat 64 offset)
    (decodes : decode ((bytes os).drop offset) = some i) (seen : observe t i = event)
    (exec : step i t = u) (next : Fetched os base u trace v) :
    Fetched os base t (event :: trace) v := by
  rw [← seen]
  apply Fetched.next live
  · have small : offset < 2^64 := by
      cases os <;> simp [bytes] at bound <;> omega
    unfold fetch
    rw [memory_image entry frame, pc, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact decodes
  · rw [exec]
    exact next

private theorem value_q (x : Address) : Value.trunc .q x = x := by
  exact BitVec.and_allOnes

private theorem load_q (old x : Address) : Value.writeView .q old x = x := rfl

private theorem addOffset (base : Address) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem zf_sub (x y : Address) (f : Flags) : (Flags.sub .q x y f).zf = (x == y) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [show (18446744073709551615 : Address) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, beq_iff_eq]
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, BitVec.and_allOnes]
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem store_out_zero (s : Cpu) (m : Mem) (h : Frame s m) (off : Nat)
    (fit : off+8 ≤ 32) : Frame s (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 off) 0) :=
  frame_output h off 0 .q fit

private def portValue (s : Cpu) : Address :=
  (portAt s.mem.read s.regs.rdi).rotateLeft 8 |>.zeroExtend 64

private theorem rot_port (s : Cpu) (v : BitVec 16) (h : s.regs.rcx = v.zeroExtend 64) :
    Value.trunc .w (rot s).regs.rcx = (v.rotateLeft 8).zeroExtend 64 := by
  simp only [rot, Cpu.undefBit, Regs.set, h, Value.trunc, Size.mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have offsets : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases offsets with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]


private theorem Fetched.append {os base s t u first second}
    (a : Fetched os base s first t) (b : Fetched os base t second u) :
    Fetched os base s (first ++ second) u := by
  induction a with
  | done => exact b
  | next running fetched _ ih => exact .next running fetched (ih b)

private theorem advance {os base family s t u i event}
    (entry : Entry os base family s) (offset : Nat) (bound : offset < (bytes os).length)
    (frame : Frame s t.mem) (live : t.ms = none) (pc : t.rip = base + BitVec.ofNat 64 offset)
    (decodes : decode ((bytes os).drop offset) = some i) (seen : observe t i = event)
    (exec : step i t = u) :
    Fetched os base t [event] u :=
  fetchedAt entry offset bound frame live pc decodes seen exec (.done u)

private def clearMemory (s : Cpu) : Mem :=
  let m := s.mem.writeSize .q s.regs.rsi 0
  let m := m.writeSize .q (s.regs.rsi+BitVec.ofNat 64 8) 0
  let m := m.writeSize .q (s.regs.rsi+BitVec.ofNat 64 16) 0
  m.writeSize .q (s.regs.rsi+BitVec.ofNat 64 24) 0

private def headerMemory (os : OS) (family : Family) (s : Cpu) (m : Mem) : Mem :=
  if os = .macos then
    (m.writeSize .b s.regs.rsi (BitVec.ofNat 64 (nativeLength family))).writeSize
      .b (s.regs.rsi+BitVec.ofNat 64 1) (BitVec.ofNat 64 (nativeFamily os family))
  else m.writeSize .w s.regs.rsi (BitVec.ofNat 64 (nativeFamily os family))

private def outputMemory (os : OS) (family : Family) (s : Cpu) : Mem :=
  let m := headerMemory os family s ((clearMemory s).writeSize .w (s.regs.rsi+BitVec.ofNat 64 2) (portValue s))
  let m := match family with
    | .ipv4 => m.writeSize .d (s.regs.rsi+BitVec.ofNat 64 4) (Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16)))
    | .ipv6 =>
      let m := m.writeSize .q (s.regs.rsi+BitVec.ofNat 64 8) (s.mem.readSize .q (s.regs.rdi+16))
      m.writeSize .q (s.regs.rsi+BitVec.ofNat 64 16) (s.mem.readSize .q (s.regs.rdi+24))
  m.writeSize .q s.regs.rdx (BitVec.ofNat 64 (nativeLength family))

private def pcAt (base : Address) (offset : Nat) := base + BitVec.ofNat 64 offset

private theorem readPort {os base family s m} (entry : Entry os base family s) (h : Frame s m) :
    m.readSize .q (s.regs.rdi+8) = (portAt s.mem.read s.regs.rdi).zeroExtend 64 := by
  exact (input_unchanged entry h .q 8 (by decide)).trans entry.port

private theorem readFamily {os base family s m} (entry : Entry os base family s) (h : Frame s m) :
    m.readSize .q s.regs.rdi = BitVec.ofNat 64 family.portableCode := by
  have eq : m.readSize .q (s.regs.rdi+0#64) = s.mem.readSize .q (s.regs.rdi+0#64) :=
    input_unchanged entry h .q 0 (by decide)
  rw [BitVec.add_zero] at eq
  exact eq.trans entry.family

private theorem offset0 (s : Cpu) (m : Mem) (fr : Frame s m) :
    Frame s (m.writeSize .q s.regs.rsi 0) := by simpa using store_out_zero s m fr 0 (by decide)

private theorem target_canonical {os base family s} (e : Entry os base family s)
    (o : Nat) (bound : o < (bytes os).length) : canonical (pcAt base o) = true :=
  e.canonicalCode _ ⟨o, bound, rfl⟩

private theorem entryStatus (s : Cpu) (base : Address) (r : Nat) (live : s.ms = none) (pc : s.rip = pcAt base r) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
    { (clear s) with rip := pcAt base (r+2) } := by
  rw [step_clear s live]
  simp only [clear, Cpu.undefBit, pc, pcAt, addOffset, show (2 : Address) = BitVec.ofNat 64 2 from rfl]

private def prefixTrace (b : Buffers) (base : Address) : List TraceEvent :=
  [(pcAt base 0, none, none), (pcAt base 2, none, some (b.output, 8)),
   (pcAt base 5, none, some (b.output+8, 8)), (pcAt base 9, none, some (b.output+16, 8)),
   (pcAt base 13, none, some (b.output+24, 8)), (pcAt base 17, some (b.input+8, 8), none),
   (pcAt base 21, none, none), (pcAt base 25, none, some (b.output+2, 2)),
   (pcAt base 29, some (b.input, 8), none), (pcAt base 33, none, none)]

private def familyEntry (os : OS) (family : Family) : Nat :=
  match os, family with
  | .macos, .ipv6 => 58
  | _, .ipv6 => 56
  | _, .ipv4 => 35

private def afterPrefix (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let cleared := clear s
  let loaded := {cleared with regs := cleared.regs.set .rcx ((portAt s.mem.read s.regs.rdi).zeroExtend 64)}
  let reversed := rot loaded
  { reversed with
    mem := (clearMemory s).writeSize .w (s.regs.rsi+2) (portValue s)
    rip := pcAt base (familyEntry os family)
    flags := Flags.sub .q (BitVec.ofNat 64 family.portableCode) 6 reversed.flags }

private theorem replayPrefix {os base family s} (e : Entry os base family s) :
    Fetched os base s (prefixTrace (buffers s) base) (afterPrefix os base family s) := by
  let t1 := { (clear s) with rip := pcAt base 2 }
  let t2 := { t1 with mem := s.mem.writeSize .q s.regs.rsi 0, rip := pcAt base 5 }
  let t3 := { t2 with mem := t2.mem.writeSize .q (s.regs.rsi+8) 0, rip := pcAt base 9 }
  let t4 := { t3 with mem := t3.mem.writeSize .q (s.regs.rsi+16) 0, rip := pcAt base 13 }
  let t5 := { t4 with mem := t4.mem.writeSize .q (s.regs.rsi+24) 0, rip := pcAt base 17 }
  let t6 := { t5 with regs := t5.regs.set .rcx ((portAt s.mem.read s.regs.rdi).zeroExtend 64), rip := pcAt base 21 }
  let t7 := { (rot t6) with rip := pcAt base 25 }
  let t8 := { t7 with mem := t7.mem.writeSize .w (s.regs.rsi+2) (portValue s), rip := pcAt base 29 }
  let t9 := { t8 with flags := Flags.sub .q (BitVec.ofNat 64 family.portableCode) 6 t8.flags, rip := pcAt base 33 }
  have fr2 : Frame s t2.mem := offset0 s _ (frame0 s)
  have fr3 : Frame s t3.mem := store_out_zero s _ fr2 8 (by decide)
  have fr4 : Frame s t4.mem := store_out_zero s _ fr3 16 (by decide)
  have fr5 : Frame s t5.mem := store_out_zero s _ fr4 24 (by decide)
  have fr8 : Frame s t8.mem := frame_output fr5 2 (portValue s) .w (by decide)
  have p0 : s.rip = pcAt base 0 := by simpa [pcAt] using e.pc
  have h0 := entryStatus s base 0 e.running p0
  have h1 : step ⟨.mov .q (operand .rsi) (.reg .rax), 3⟩ t1 = t2 := by
    rw [step_store t1 _ _ _ _ _ e.running]
    rw [show t1.rip + BitVec.ofNat 64 3 = pcAt base 5 by rw [show t1.rip = pcAt base 2 from rfl, pcAt, addOffset]; rfl]
    rw [show t1.regs.get .rsi + ((0 : Int) : Address) = s.regs.rsi by
      change s.regs.rsi + 0#64 = s.regs.rsi; exact BitVec.add_zero _]
    rw [value_q]
    rfl
  have h2 : step ⟨.mov .q (operand .rsi 8) (.reg .rax), 4⟩ t2 = t3 := by
    rw [step_store t2 _ _ _ _ _ e.running]
    rw [show t2.rip + BitVec.ofNat 64 4 = pcAt base 9 by rw [show t2.rip = pcAt base 5 from rfl, pcAt, addOffset]; rfl]
    rw [value_q]
    rfl
  have h3 : step ⟨.mov .q (operand .rsi 16) (.reg .rax), 4⟩ t3 = t4 := by
    rw [step_store t3 _ _ _ _ _ e.running]
    rw [show t3.rip + BitVec.ofNat 64 4 = pcAt base 13 by rw [show t3.rip = pcAt base 9 from rfl, pcAt, addOffset]; rfl]
    rw [value_q]
    rfl
  have h4 : step ⟨.mov .q (operand .rsi 24) (.reg .rax), 4⟩ t4 = t5 := by
    rw [step_store t4 _ _ _ _ _ e.running]
    rw [show t4.rip + BitVec.ofNat 64 4 = pcAt base 17 by rw [show t4.rip = pcAt base 13 from rfl, pcAt, addOffset]; rfl]
    rw [value_q]
    rfl
  have h5 : step ⟨.mov .q (.reg .rcx) (operand .rdi 8), 4⟩ t5 = t6 := by
    rw [step_load t5 _ _ _ _ _ e.running]
    rw [show t5.rip + BitVec.ofNat 64 4 = pcAt base 21 by rw [show t5.rip = pcAt base 17 from rfl, pcAt, addOffset]; rfl]
    change { t5 with regs := t5.regs.set .rcx (t5.mem.readSize .q (s.regs.rdi+8)), rip := pcAt base 21 } = t6
    rw [readPort e fr5]
  have h6 : step ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩ t6 = t7 := by
    rw [step_rot t6 e.running]
    have pc : (rot t6).rip = pcAt base 25 := by
      change pcAt base 21 + 4#64 = pcAt base 25
      exact addOffset base 21 4
    cases h : rot t6 <;> simp_all only [t7]
  have h7 : step ⟨.mov .w (operand .rsi 2) (.reg .rcx), 4⟩ t7 = t8 := by
    rw [step_store t7 _ _ _ _ _ e.running]
    rw [show t7.rip + BitVec.ofNat 64 4 = pcAt base 29 by rw [show t7.rip = pcAt base 25 from rfl, pcAt, addOffset]; rfl]
    have a := rot_port t6 (portAt s.mem.read s.regs.rdi) (by rfl)
    change { t7 with
      mem := t7.mem.writeSize .w (s.regs.rsi+2) (Value.trunc .w (rot t6).regs.rcx)
      rip := pcAt base 29 } = t8
    rw [a]
    rfl
  have h8 : step ⟨.bin .cmp .q (operand .rdi) (.imm 6), 4⟩ t8 = t9 := by
    rw [step_cmp t8 e.running]
    rw [show t8.rip + 4 = pcAt base 33 by rw [show t8.rip = pcAt base 29 from rfl, pcAt, BitVec.add_assoc]; rfl]
    change { t8 with flags := Flags.sub .q (t8.mem.readSize .q s.regs.rdi) 6 t8.flags, rip := pcAt base 33 } = t9
    rw [readFamily e fr8]
  have p9 (delta : Nat) (bound : 35+delta < (bytes os).length) :
      canonical (t9.rip + 2 + BitVec.ofNat 64 delta) = true := by
    rw [show t9.rip + 2 = pcAt base 35 by rw [show t9.rip = pcAt base 33 from rfl, pcAt, BitVec.add_assoc]; rfl]
    rw [pcAt, addOffset]
    exact target_canonical e (35+delta) bound
  have done9 (delta : Nat) (bound : 35+delta < (bytes os).length)
      (entry : familyEntry os .ipv6 = 35+delta) :
      step ⟨.jcc .e (BitVec.ofNat 64 delta), 2⟩ t9 = afterPrefix os base family s := by
    rw [step_branch t9 _ e.running (p9 delta bound)]
    rw [show t9.rip + 2 = pcAt base 35 by rw [show t9.rip = pcAt base 33 from rfl, pcAt, BitVec.add_assoc]; rfl]
    change { t9 with
      rip := if (Flags.sub .q (BitVec.ofNat 64 family.portableCode) 6 t8.flags).zf then
        pcAt base 35 + BitVec.ofNat 64 delta else pcAt base 35 } = _
    rw [zf_sub]
    rw [show pcAt base 35 + BitVec.ofNat 64 delta = pcAt base (35+delta) by rw [pcAt, addOffset]; rfl]
    cases family
    · simp only [Family.portableCode, show (BitVec.ofNat 64 4 == (6 : Address)) = false from rfl, Bool.false_eq_true, if_false]
      cases os <;> rfl
    · simp only [Family.portableCode, show (BitVec.ofNat 64 6 == (6 : Address)) = true from rfl,
        if_true, ← entry]
      rfl
  unfold prefixTrace
  refine fetchedAt (t := s) (u := t1) (i := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) e 0
    (by cases os <;> decide) (frame0 s) e.running p0 (by cases os <;> decide +kernel) ?_ h0 ?_
  · unfold observe; rw [p0]
  refine fetchedAt (t := t1) (u := t2) (i := ⟨.mov .q (operand .rsi) (.reg .rax), 3⟩) e 2
    (by cases os <;> decide) (frame0 s) e.running rfl (by cases os <;> decide +kernel) ?_ h1 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t2) (u := t3) (i := ⟨.mov .q (operand .rsi 8) (.reg .rax), 4⟩) e 5
    (by cases os <;> decide) fr2 e.running rfl (by cases os <;> decide +kernel) ?_ h2 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t3) (u := t4) (i := ⟨.mov .q (operand .rsi 16) (.reg .rax), 4⟩) e 9
    (by cases os <;> decide) fr3 e.running rfl (by cases os <;> decide +kernel) ?_ h3 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t4) (u := t5) (i := ⟨.mov .q (operand .rsi 24) (.reg .rax), 4⟩) e 13
    (by cases os <;> decide) fr4 e.running rfl (by cases os <;> decide +kernel) ?_ h4 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t5) (u := t6) (i := ⟨.mov .q (.reg .rcx) (operand .rdi 8), 4⟩) e 17
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h5 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t6) (u := t7) (i := ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩) e 21
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h6 ?_
  · rfl
  refine fetchedAt (t := t7) (u := t8) (i := ⟨.mov .w (operand .rsi 2) (.reg .rcx), 4⟩) e 25
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h7 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t8) (u := t9) (i := ⟨.bin .cmp .q (operand .rdi) (.imm 6), 4⟩) e 29
    (by cases os <;> decide) fr8 e.running rfl (by cases os <;> decide +kernel) ?_ h8 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl]
  cases os
  · exact fetchedAt (t := t9) (i := ⟨.jcc .e 21, 2⟩) e 33 (by decide) fr8 e.running rfl
      (by decide +kernel) rfl (done9 21 (by decide) rfl) (.done _)
  · exact fetchedAt (t := t9) (i := ⟨.jcc .e 23, 2⟩) e 33 (by decide) fr8 e.running rfl
      (by decide +kernel) rfl (done9 23 (by decide) rfl) (.done _)
  · exact fetchedAt (t := t9) (i := ⟨.jcc .e 21, 2⟩) e 33 (by decide) fr8 e.running rfl
      (by decide +kernel) rfl (done9 21 (by decide) rfl) (.done _)

/-- Every public profile and family takes the verified fetched path through dispatch. -/
theorem fetched_prefix {os base family s} (e : Entry os base family s) :
    Fetched os base s ((expectedTrace os base family (buffers s) s.regs.rsp).take 10)
      (afterPrefix os base family s) := by
  have spec := replayPrefix e
  cases os <;> cases family <;> exact spec

private def putMem (t : Cpu) (m : Mem) (pc : Address) : Cpu := { t with mem := m, rip := pc }
private def putReg (t : Cpu) (r : GPR) (v pc : Address) : Cpu :=
  { t with regs := t.regs.set r v, rip := pc }

private theorem pcAdd (base : Address) (off len : Nat) :
    pcAt base off + BitVec.ofNat 64 len = pcAt base (off+len) := addOffset base off len

private def putTrace (base ptr : Address) (off n : Nat) : TraceEvent :=
  (pcAt base off, none, some (ptr, n))

private def getTrace (base ptr : Address) (off n : Nat) : TraceEvent :=
  (pcAt base off, some (ptr, n), none)

private def touched (base : Address) (off : Nat) : TraceEvent := (pcAt base off, none, none)

private theorem writeImmAt {os base family s} (e : Entry os base family s) (t : Cpu)
    (fr : Frame s t.mem) (live : t.ms = none) (site width : Nat) (p : GPR) (disp : Int)
    (sz : Size) (value : Address)
    (pc : t.rip = pcAt base site) (fit : site < (bytes os).length)
    (decoded : decode ((bytes os).drop site) = some ⟨.mov sz (operand p disp) (.imm value), width⟩) :
    Fetched os base t [putTrace base (t.regs.get p + (↑disp : Address)) site sz.bytes]
      (putMem t (t.mem.writeSize sz (t.regs.get p + (↑disp : Address)) (Value.trunc sz value))
        (pcAt base (site+width))) := by
  apply advance e site fit fr live pc decoded
  · simp [observe, operand, Ea.addr, Ea.offset, pc, putTrace]
  · rw [step_imm _ _ _ _ _ _ live, pc, pcAdd]
    rfl

private theorem writeRegAt {os base family s} (e : Entry os base family s) (t : Cpu)
    (fr : Frame s t.mem) (live : t.ms = none) (site width : Nat) (p r : GPR) (disp : Int)
    (sz : Size) (pc : t.rip = pcAt base site) (fit : site < (bytes os).length)
    (decoded : decode ((bytes os).drop site) = some ⟨.mov sz (operand p disp) (.reg r), width⟩) :
    Fetched os base t [putTrace base (t.regs.get p + (↑disp : Address)) site sz.bytes]
      (putMem t (t.mem.writeSize sz (t.regs.get p + (↑disp : Address)) (Value.trunc sz (t.regs.get r)))
        (pcAt base (site+width))) := by
  apply advance e site fit fr live pc decoded
  · simp [observe, operand, Ea.addr, Ea.offset, pc, putTrace]
  · rw [step_store _ _ _ _ _ _ live, pc, pcAdd]
    rfl

private theorem readRegAt {os base family s} (e : Entry os base family s) (t : Cpu)
    (fr : Frame s t.mem) (live : t.ms = none) (site width : Nat) (p r : GPR) (disp : Int)
    (sz : Size) (pc : t.rip = pcAt base site) (fit : site < (bytes os).length)
    (decoded : decode ((bytes os).drop site) = some ⟨.mov sz (.reg r) (operand p disp), width⟩) :
    Fetched os base t [getTrace base (t.regs.get p + (↑disp : Address)) site sz.bytes]
      (putReg t r (Value.writeView sz (t.regs.get r)
        (t.mem.readSize sz (t.regs.get p + (↑disp : Address)))) (pcAt base (site+width))) := by
  apply advance e site fit fr live pc decoded
  · simp [observe, operand, Ea.addr, Ea.offset, pc, getTrace]
  · rw [step_load _ _ _ _ _ _ live, pc, pcAdd]
    rfl

private theorem clearAt {os base family s} (e : Entry os base family s) (t : Cpu)
    (fr : Frame s t.mem) (live : t.ms = none) (site : Nat)
    (pc : t.rip = pcAt base site) (fit : site < (bytes os).length)
    (decoded : decode ((bytes os).drop site) = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) :
    Fetched os base t [touched base site] { (clear t) with rip := pcAt base (site+2) } := by
  apply advance e site fit fr live pc decoded
  · simp [observe, pc, touched]
  · exact entryStatus t base site live pc

private theorem retAt {os base family s} (e : Entry os base family s) (t : Cpu)
    (fr : Frame s t.mem) (live : t.ms = none) (site : Nat) (stack : t.regs.rsp = s.regs.rsp)
    (pc : t.rip = pcAt base site) (fit : site < (bytes os).length)
    (decoded : decode ((bytes os).drop site) = some ⟨.ret, 1⟩) :
    Fetched os base t [getTrace base s.regs.rsp site 8]
      { t with regs := {t.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp } := by
  apply advance e site fit fr live pc decoded
  · simp [observe, pc, getTrace, stack]
  · have same : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [stack, stack_unchanged e fr]
    have good : canonical (t.mem.readSize .q t.regs.rsp) = true := same ▸ e.returnAddress
    rw [step_ret t live good, stack, stack_unchanged e fr]

private theorem framePrefix (os : OS) (family : Family) (s : Cpu) (base : Address) :
    Frame s (afterPrefix os base family s).mem := by
  apply frame_output (off := 2) (size := .w) _ (portValue s) (by decide)
  apply store_out_zero (off := 24) _ _ _ (by decide)
  apply store_out_zero (off := 16) _ _ _ (by decide)
  apply store_out_zero (off := 8) _ _ _ (by decide)
  exact offset0 s _ (frame0 s)

private def headerTrace (os : OS) (family : Family) (s : Cpu) (base : Address) : List TraceEvent :=
  let off := familyEntry os family
  if os = .macos then [putTrace base s.regs.rsi off 1, putTrace base (s.regs.rsi+1) (off+3) 1]
  else [putTrace base s.regs.rsi off 2]

private def payloadSite (os : OS) (family : Family) : Nat :=
  familyEntry os family + if os = .macos then 7 else 5

private def afterHeader (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := afterPrefix os base family s
  putMem t (headerMemory os family s t.mem) (pcAt base (payloadSite os family))

private theorem replayHeader {os base family s} (e : Entry os base family s) :
    Fetched os base (afterPrefix os base family s) (headerTrace os family s base)
      (afterHeader os base family s) := by
  let t := afterPrefix os base family s
  let off := familyEntry os family
  have fr := framePrefix os family s base
  have live : t.ms = none := e.running
  by_cases mac : os = .macos
  · subst os
    let n := BitVec.ofNat 64 (nativeLength family)
    let a := BitVec.ofNat 64 (nativeFamily .macos family)
    let t1 := putMem t (t.mem.writeSize .b s.regs.rsi n) (pcAt base (off+3))
    have first : Fetched .macos base t [putTrace base s.regs.rsi off 1] t1 := by
      have path := writeImmAt e t fr live off 3 .rsi 0 .b n rfl (by cases family <;> decide)
        (by cases family <;> decide +kernel)
      change Fetched .macos base t [putTrace base (s.regs.rsi+0#64) off 1]
        (putMem t (t.mem.writeSize .b (s.regs.rsi+0#64) (Value.trunc .b n)) (pcAt base (off+3))) at path
      rw [BitVec.add_zero] at path
      have masked : Value.trunc .b n = n := by cases family <;> decide +kernel
      rw [masked] at path
      exact path
    have fr1 : Frame s t1.mem := by
      simpa [t1, putMem, buffers] using frame_output fr 0 n .b (by decide)
    have second := writeImmAt e t1 fr1 live (off+3) 4 .rsi 1 .b a rfl
      (by cases family <;> decide) (by cases family <;> decide +kernel)
    have maskA : Value.trunc .b a = a := by cases family <;> decide +kernel
    rw [maskA] at second
    change Fetched .macos base t [putTrace base s.regs.rsi off 1, putTrace base (s.regs.rsi+1) (off+3) 1]
      (afterHeader .macos base family s)
    exact first.append second
  · let a := BitVec.ofNat 64 (nativeFamily os family)
    have fit : off < (bytes os).length := by cases os <;> cases family <;> decide
    have decoder : decode ((bytes os).drop off) = some ⟨.mov .w (operand .rsi) (.imm a), 5⟩ := by
      cases os
      · cases family <;> decide +kernel
      · exact False.elim (mac rfl)
      · cases family <;> decide +kernel
    have path := writeImmAt e t fr live off 5 .rsi 0 .w a rfl fit decoder
    change Fetched os base t [putTrace base (s.regs.rsi+0#64) off 2]
      (putMem t (t.mem.writeSize .w (s.regs.rsi+0#64) (Value.trunc .w a)) (pcAt base (off+5))) at path
    rw [BitVec.add_zero] at path
    have masked : Value.trunc .w a = a := by cases os <;> cases family <;> decide +kernel
    rw [masked] at path
    simpa only [headerTrace, afterHeader, payloadSite, headerMemory, mac, if_false,
      show t = afterPrefix os base family s from rfl, show off = familyEntry os family from rfl] using path

private theorem frameHeader (os : OS) (base : Address) (family : Family) (s : Cpu) :
    Frame s (afterHeader os base family s).mem := by
  have fr := framePrefix os family s base
  by_cases mac : os = .macos
  · have one := frame_output fr 0 (BitVec.ofNat 64 (nativeLength family)) .b (by decide)
    have two := frame_output (by simpa [buffers] using one) 1
      (BitVec.ofNat 64 (nativeFamily os family)) .b (by decide)
    simpa [afterHeader, headerMemory, mac, putMem, buffers] using two
  · have one := frame_output fr 0 (BitVec.ofNat 64 (nativeFamily os family)) .w (by decide)
    simpa [afterHeader, headerMemory, mac, putMem, buffers] using one

private def payloadMemory (os : OS) (base : Address) (family : Family) (s : Cpu) : Mem :=
  let m := (afterHeader os base family s).mem
  match family with
  | .ipv4 => m.writeSize .d (s.regs.rsi+4) (Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16)))
  | .ipv6 =>
    let m := m.writeSize .q (s.regs.rsi+8) (s.mem.readSize .q (s.regs.rdi+16))
    m.writeSize .q (s.regs.rsi+16) (s.mem.readSize .q (s.regs.rdi+24))

private def endOfPayload (os : OS) (family : Family) : Nat :=
  payloadSite os family + (if family = .ipv4 then 6 else 16)

private def payloadTrace (os : OS) (base : Address) (family : Family) (s : Cpu) : List TraceEvent :=
  let off := payloadSite os family
  match family with
  | .ipv4 => [getTrace base (s.regs.rdi+16) off 4, putTrace base (s.regs.rsi+4) (off+3) 4]
  | .ipv6 =>
    [getTrace base (s.regs.rdi+16) off 8, putTrace base (s.regs.rsi+8) (off+4) 8,
     getTrace base (s.regs.rdi+24) (off+8) 8, putTrace base (s.regs.rsi+16) (off+12) 8]

private def afterPayload (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := afterHeader os base family s
  let value := match family with
    | .ipv4 => Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16))
    | .ipv6 => s.mem.readSize .q (s.regs.rdi+24)
  putMem (putReg t .rax value t.rip) (payloadMemory os base family s) (pcAt base (endOfPayload os family))

private theorem trunc_d_twice (v : Address) : Value.trunc .d (Value.trunc .d v) = Value.trunc .d v := by
  simp [Value.trunc, Size.mask, BitVec.and_assoc]

private theorem replayIPv4 {os base s} (e : Entry os base .ipv4 s) :
    Fetched os base (afterHeader os base .ipv4 s) (payloadTrace os base .ipv4 s)
      (afterPayload os base .ipv4 s) := by
  let t := afterHeader os base .ipv4 s
  let off := payloadSite os .ipv4
  let v := Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16))
  let u := putReg t .rax v (pcAt base (off+3))
  have fr := frameHeader os base .ipv4 s
  have same : t.mem.readSize .d (s.regs.rdi+16) = s.mem.readSize .d (s.regs.rdi+16) :=
    input_unchanged e fr .d 16 (by decide)
  have loaded := readRegAt e t fr e.running off 3 .rdi .rax 16 .d rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base t [getTrace base (s.regs.rdi+16) off 4]
    (putReg t .rax (Value.trunc .d (t.mem.readSize .d (s.regs.rdi+16))) (pcAt base (off+3))) at loaded
  rw [same] at loaded
  have stored := writeRegAt e u fr e.running (off+3) 3 .rsi .rax 4 .d rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u [putTrace base (s.regs.rsi+4) (off+3) 4]
    (putMem u (t.mem.writeSize .d (s.regs.rsi+4) (Value.trunc .d v)) (pcAt base (off+3+3))) at stored
  rw [show v = Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16)) from rfl, trunc_d_twice] at stored
  exact loaded.append stored

private theorem replayIPv6 {os base s} (e : Entry os base .ipv6 s) :
    Fetched os base (afterHeader os base .ipv6 s) (payloadTrace os base .ipv6 s)
      (afterPayload os base .ipv6 s) := by
  let t := afterHeader os base .ipv6 s
  let off := payloadSite os .ipv6
  let v1 := s.mem.readSize .q (s.regs.rdi+16)
  let v2 := s.mem.readSize .q (s.regs.rdi+24)
  let u1 := putReg t .rax v1 (pcAt base (off+4))
  let u2 := putMem u1 (t.mem.writeSize .q (s.regs.rsi+8) v1) (pcAt base (off+8))
  let u3 := putReg u2 .rax v2 (pcAt base (off+12))
  have fr := frameHeader os base .ipv6 s
  have fr2 : Frame s u2.mem := frame_output fr 8 v1 .q (by decide)
  have same1 : t.mem.readSize .q (s.regs.rdi+16) = v1 :=
    input_unchanged e fr .q 16 (by decide)
  have same2 : u2.mem.readSize .q (s.regs.rdi+24) = v2 :=
    input_unchanged e fr2 .q 24 (by decide)
  have load1 := readRegAt e t fr e.running off 4 .rdi .rax 16 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base t [getTrace base (s.regs.rdi+16) off 8]
    (putReg t .rax (t.mem.readSize .q (s.regs.rdi+16)) (pcAt base (off+4))) at load1
  rw [same1] at load1
  have store1 := writeRegAt e u1 fr e.running (off+4) 4 .rsi .rax 8 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u1 [putTrace base (s.regs.rsi+8) (off+4) 8]
    (putMem u1 (t.mem.writeSize .q (s.regs.rsi+8) (Value.trunc .q v1)) (pcAt base (off+8))) at store1
  rw [value_q] at store1
  have load2 := readRegAt e u2 fr2 e.running (off+8) 4 .rdi .rax 24 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u2 [getTrace base (s.regs.rdi+24) (off+8) 8]
    (putReg u2 .rax (u2.mem.readSize .q (s.regs.rdi+24)) (pcAt base (off+12))) at load2
  rw [same2] at load2
  have store2 := writeRegAt e u3 fr2 e.running (off+12) 4 .rsi .rax 16 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u3 [putTrace base (s.regs.rsi+16) (off+12) 8]
    (putMem u3 (u2.mem.writeSize .q (s.regs.rsi+16) (Value.trunc .q v2)) (pcAt base (off+16))) at store2
  rw [value_q] at store2
  have folded : (putMem u3 (u2.mem.writeSize .q (s.regs.rsi+16) v2)
      (pcAt base (off+16))) = afterPayload os base .ipv6 s := by
    simp [u3, u2, u1, afterPayload, putMem, putReg, Regs.set, payloadMemory, endOfPayload, off, t, v1, v2]
  rw [folded] at store2
  exact load1.append (store1.append (load2.append store2))

private theorem framePayload (os : OS) (base : Address) (family : Family) (s : Cpu) :
    Frame s (afterPayload os base family s).mem := by
  have fr := frameHeader os base family s
  cases family
  · exact frame_output fr 4 (Value.trunc .d (s.mem.readSize .d (s.regs.rdi+16))) .d (by decide)
  · exact frame_output
      (frame_output fr 8 (s.mem.readSize .q (s.regs.rdi+16)) .q (by decide))
      16 (s.mem.readSize .q (s.regs.rdi+24)) .q (by decide)

private def finishTrace (os : OS) (base : Address) (family : Family) (s : Cpu) : List TraceEvent :=
  let site := endOfPayload os family
  [putTrace base s.regs.rdx site 8, touched base (site+7), getTrace base s.regs.rsp (site+9) 8]

private theorem output_eq (os : OS) (base : Address) (family : Family) (s : Cpu) :
    (afterPayload os base family s).mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 (nativeLength family)) =
      outputMemory os family s := by
  cases family <;> rfl

private def returned (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := clear (afterPayload os base family s)
  { t with
    mem := outputMemory os family s
    regs := { t.regs with rsp := s.regs.rsp + 8 }
    rip := s.mem.readSize .q s.regs.rsp }

private theorem replayFinish {os base family s} (e : Entry os base family s) :
    Fetched os base (afterPayload os base family s) (finishTrace os base family s)
      (returned os base family s) := by
  let t := afterPayload os base family s
  let off := endOfPayload os family
  let length := BitVec.ofNat 64 (nativeLength family)
  let u := putMem t (t.mem.writeSize .q s.regs.rdx length) (pcAt base (off+7))
  let v := { (clear u) with rip := pcAt base (off+9) }
  have fr := framePayload os base family s
  have fr1 : Frame s u.mem := frame_length fr _
  have wr := writeImmAt e t fr e.running off 7 .rdx 0 .q length rfl
    (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide +kernel)
  have wr' : Fetched os base t [putTrace base s.regs.rdx off 8] u := by
    change Fetched os base t [putTrace base (s.regs.rdx+0#64) off 8]
      (putMem t (t.mem.writeSize .q (s.regs.rdx+0#64) (Value.trunc .q length)) (pcAt base (off+7))) at wr
    rw [BitVec.add_zero, value_q] at wr
    exact wr
  have code := clearAt e u fr1 e.running (off+7) rfl
    (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide +kernel)
  have stop := retAt e v fr1 e.running (off+9) rfl rfl
    (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide +kernel)
  have result : { v with regs := {v.regs with rsp := s.regs.rsp+8 }, rip := s.mem.readSize .q s.regs.rsp } =
      returned os base family s := by
    have memEq : v.mem = outputMemory os family s := output_eq os base family s
    exact congrArg (fun m => { v with
      mem := m
      regs := {v.regs with rsp := s.regs.rsp+8 }
      rip := s.mem.readSize .q s.regs.rsp }) memEq
  rw [result] at stop
  exact wr'.append (code.append stop)

private theorem normal {os base family s} (e : Entry os base family s) :
    NormalReturn s (returned os base family s) := by
  simp [NormalReturn, returned, ambient, afterPayload, afterHeader, afterPrefix, putMem, putReg,
    clear, rot, Cpu.undefBit, Regs.set, status, e.running, Flags.logic, Flags.fromResult,
    Flags.rotFlags, Flags.sub]

private theorem fetchedReturn {os base family s} (e : Entry os base family s) :
    Fetched os base s (expectedTrace os base family (buffers s) s.regs.rsp)
      (returned os base family s) := by
  have payload : Fetched os base (afterHeader os base family s) (payloadTrace os base family s)
      (afterPayload os base family s) := by
    cases family
    · exact replayIPv4 e
    · exact replayIPv6 e
  have path := (replayPrefix e).append ((replayHeader e).append (payload.append (replayFinish e)))
  cases os <;> cases family <;> exact path

private theorem offset_eq {p : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (h : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg (fun x : Address => x-p) h
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at eq
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat eq

private theorem writeN_at (m : Mem) (p v : Address) {n i : Nat} (fit : n ≤ 2^64) (hi : i < n) :
    (m.writeN p v n).read (p + BitVec.ofNat 64 i) =
      (v >>> (8*i)).setWidth 8 := by
  induction n generalizing m p v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Mem.writeN, Nat.mul_zero, BitVec.ushiftRight_zero]
      rw [BitVec.add_zero]
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read p = v.setWidth 8
      rw [writeN_frame]
      · exact Mem.read_write_same _ _ _
      · rintro ⟨j, hj, eq⟩
        have a : p + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (1+j) := by
          calc
            _ = p := BitVec.add_zero _
            _ = p+1#64+BitVec.ofNat 64 j := eq
            _ = _ := addOffset p 1 j
        have no := offset_eq (by omega : 0 < 2^64) (by omega : 1+j < 2^64) a
        omega
    | succ i =>
      simp only [Mem.writeN]
      rw [show p + BitVec.ofNat 64 (i+1) = p+1#64+BitVec.ofNat 64 i by
        rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]]
      have point := ih (m.write p (v.setWidth 8)) (p+1#64) (v >>> 8) (i := i) (by omega) (by omega)
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read
        (p+1#64+BitVec.ofNat 64 i) = _
      rw [point]
      have hshift : (v >>> 8) >>> (8*i) = v >>> (8*(i+1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
      rw [hshift]

private theorem writeN_offsets (m : Mem) (p v : Address) {off i n : Nat}
    (hi : i < 2^64) (hn : off+n ≤ 2^64) :
    (m.writeN (p + BitVec.ofNat 64 off) v n).read (p + BitVec.ofNat 64 i) =
    if off ≤ i ∧ i < off+n then (v >>> (8*(i-off))).setWidth 8
    else m.read (p + BitVec.ofNat 64 i) := by
  split
  next inside =>
    have rel : i = off+(i-off) := by omega
    have addr : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 off + BitVec.ofNat 64 (i-off) := by
      rw [addOffset, ← rel]
    rw [addr]
    exact writeN_at _ _ _ (by omega) (by omega)
  next outside =>
    apply writeN_frame
    rintro ⟨j, hj, eq⟩
    rw [addOffset] at eq
    have := offset_eq hi (by omega : off+j < 2^64) eq
    omega

private theorem writeSize_offsets (m : Mem) (p v : Address) (off i : Nat) (sz : Size)
    (hi : i < 2^64) (hn : off+sz.bytes ≤ 2^64) :
    (m.writeSize sz (p + BitVec.ofNat 64 off) v).read (p + BitVec.ofNat 64 i) =
    if off ≤ i ∧ i < off+sz.bytes then (v >>> (8*(i-off))).setWidth 8
    else m.read (p + BitVec.ofNat 64 i) :=
  writeN_offsets m p v hi hn

private theorem storeLength_away {os base family s} (e : Entry os base family s)
    (m : Mem) (value p : Address) (inOutput : Within s.regs.rsi 32 p) :
    (m.writeSize .q s.regs.rdx value).read p = m.read p := by
  apply writeN_frame
  intro hin
  exact e.extents.outputLength p inOutput hin

private theorem bytesOfLoaded (m : Mem) (p : Address) {i n : Nat} (h : i < n) (hn : n ≤ 8) :
    ((m.readN p n) >>> (8*i)).setWidth 8 = m.read (p + BitVec.ofNat 64 i) := by
  induction n generalizing i p with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Mem.readN, Nat.mul_zero, BitVec.ushiftRight_zero]
      rw [show (p + BitVec.ofNat 64 0) = p from BitVec.add_zero _]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hj, show j < 64 by omega]
    | succ i =>
      have base := ih (p+1#64) (i := i) (by omega) (by omega)
      rw [show p + BitVec.ofNat 64 (i+1) = (p+1#64) + BitVec.ofNat 64 i by
        rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc], ← base]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbound : j + 8*i + 8 < 64 := by omega
      simp [Mem.readN, Nat.mul_succ, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hj,
        show 8 ≤ 8*i+8+j by omega, show ¬8*i+8+j < 8 by omega,
        show ¬8*i+8+j < 8 ∧ j < 64 by omega, show 8*i+8+j < 64 by omega,
        show 8*i+8+j-8 = 8*i+j by omega, ← BitVec.getLsbD_eq_getElem]

private theorem ethPort (high low : BitVec 8) :
    (EthLib.Base.ByteOrder.toBE 2 (high ++ low).toNat).toArray.toList =
      [UInt8.ofBitVec high, UInt8.ofBitVec low] := by
  have pack : (high ++ low).toNat = high.toNat * 256 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt]
    simp [Nat.shiftLeft_eq]
  have hi := high.isLt
  have lo := low.isLt
  simp [EthLib.Base.ByteOrder.toBE, EthLib.Base.ByteOrder.toBE.go]
  constructor <;> apply UInt8.toNat_inj.mp <;> simp [pack] <;> omega

private theorem port0 (high low : BitVec 8) :
    (((high ++ low).rotateLeft 8).zeroExtend 64).setWidth 8 = high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, show i + 8 < 16 by omega]
  rw [BitVec.getLsbD_append]
  simp [show ¬8+i < 8 by omega, show 8+i < 16 by omega, ← BitVec.getLsbD_eq_getElem]

private theorem port1 (high low : BitVec 8) :
    ((((high ++ low).rotateLeft 8).zeroExtend 64) >>> 8).setWidth 8 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, show i+8 < 16 by omega, show ¬i+8 < 8 by omega]
  simp [show ¬8+i < 8 by omega, show 8+i < 16 by omega, show 8+i < 64 by omega,
    BitVec.getLsbD_append, hi, ← BitVec.getLsbD_eq_getElem]
  rw [BitVec.getLsbD_append]
  simp [hi]

private theorem bytesOfTruncD (m : Mem) (p : Address) {i : Nat} (hi : i < 4) :
    ((Value.trunc .d (m.readSize .d p)) >>> (8*i)).setWidth 8 = m.read (p + BitVec.ofNat 64 i) := by
  rw [← bytesOfLoaded m p hi (by decide : 4 ≤ 8)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : 8*i+j < 32 := by omega
  have mask : (0xffffffff#64).getLsbD (8*i+j) = true := by
    change ((BitVec.allOnes 32).zeroExtend 64).getLsbD (8*i+j) = true
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h,
      show 8*i+j < 64 by omega, decide_true, Bool.true_and]
  simp [Mem.readSize, Size.bytes, Value.trunc, Size.mask, BitVec.getLsbD_setWidth,
    show 8*i+j < 64 by omega, hj, mask, ← BitVec.getLsbD_eq_getElem]

private theorem storeAtBase (m : Mem) (p v : Address) (i : Nat) (sz : Size)
    (hi : i < 2^64) :
    (m.writeSize sz p v).read (p + BitVec.ofNat 64 i) =
    if i < sz.bytes then (v >>> (8*i)).setWidth 8 else m.read (p + BitVec.ofNat 64 i) := by
  have fit : 0+sz.bytes ≤ 2^64 := by cases sz <;> decide
  have eq := writeSize_offsets m p v 0 i sz hi fit
  change (m.writeSize sz (p+0#64) v).read (p+BitVec.ofNat 64 i) = _ at eq
  rw [BitVec.add_zero] at eq
  simpa using eq

private theorem lenByte {os base family s} (e : Entry os base family s) (i : Fin 8) :
    (outputMemory os family s).read (s.regs.rdx + BitVec.ofNat 64 i.val) =
      (lengthOutput family)[i].toBitVec := by
  rw [← output_eq os base family s]
  simp only [Mem.writeSize, Size.bytes]
  rw [writeN_at (n := 8) (i := i.val) (fit := by decide) (hi := i.isLt)]
  unfold lengthOutput EthLib.Base.ByteOrder.toLE
  have v := Vector.getElem_ofFn (n := 8) (f := fun (j : Fin 8) =>
    UInt8.ofNat (nativeLength family >>> (8 * j.val))) (i := i.val) i.isLt
  change _ = ((Vector.ofFn fun (j : Fin 8) => UInt8.ofNat
    (nativeLength family >>> (8*j.val)))[i.val]'i.isLt).toBitVec
  rw [v]
  cases family <;> rfl

private theorem storeOffsets (m : Mem) (p v : Address) (off i : Nat) (sz : Size)
    (hi : i < 32) (ho : off < 32) :
    (m.writeSize sz (p + BitVec.ofNat 64 off) v).read (p + BitVec.ofNat 64 i) =
    if off ≤ i ∧ i < off + sz.bytes then (v >>> (8*(i-off))).setWidth 8
    else m.read (p + BitVec.ofNat 64 i) := by
  apply writeSize_offsets
  · omega
  · cases sz <;> simp [Size.bytes] <;> omega

private theorem storeLiteral (m : Mem) (p v : Address) (off i : Nat) (sz : Size)
    (hi : i < 32) (ho : off < 32) :
    (m.writeSize sz (p + @OfNat.ofNat Address off inferInstance) v).read
        (p + @OfNat.ofNat Address i inferInstance) =
    if off ≤ i ∧ i < off + sz.bytes then (v >>> (8*(i-off))).setWidth 8
    else m.read (p + @OfNat.ofNat Address i inferInstance) :=
  storeOffsets m p v off i sz hi ho

private theorem storeBaseLiteral (m : Mem) (p v : Address) (i : Nat) (sz : Size)
    (hi : i < 32) :
    (m.writeSize sz p v).read (p + @OfNat.ofNat Address i inferInstance) =
    if i < sz.bytes then (v >>> (8*i)).setWidth 8
    else m.read (p + @OfNat.ofNat Address i inferInstance) :=
  storeAtBase m p v i sz (by omega)

private theorem headerList (os : OS) (family : Family) :
    nativeHeader os family =
      (if os = .macos then [UInt8.ofNat (nativeLength family), UInt8.ofNat (nativeFamily os family)]
      else [UInt8.ofNat (nativeFamily os family), 0]) := by
  cases os <;> cases family <;> rfl

private theorem ipList (s : Cpu) :
    (ipAt s.mem.read s.regs.rdi).toArray.toList =
      let byte (i : Nat) := UInt8.ofBitVec (s.mem.read (s.regs.rdi + 16 + BitVec.ofNat 64 i))
      [byte 0, byte 1, byte 2, byte 3, byte 4, byte 5, byte 6, byte 7,
       byte 8, byte 9, byte 10, byte 11, byte 12, byte 13, byte 14, byte 15] := by rfl

private theorem portByte0 (s : Cpu) :
    ((portValue s) >>> (0 : Nat)).setWidth 8 = s.mem.read (s.regs.rdi+9) :=
  port0 _ _

private theorem portByte1 (s : Cpu) :
    ((portValue s) >>> (8 : Nat)).setWidth 8 = s.mem.read (s.regs.rdi+8) :=
  port1 _ _

private theorem truncShift (m : Mem) (p : Address) (shift : Nat)
    (width : shift / 8 < 4) (aligned : shift % 8 = 0) :
    ((Value.trunc .d (m.readSize .d p)) >>> shift).setWidth 8 =
      m.read (p + BitVec.ofNat 64 (shift/8)) := by
  have h : shift = 8 * (shift / 8) := by omega
  exact (congrArg (fun n : Nat => ((Value.trunc .d (m.readSize .d p)) >>> n).setWidth 8) h).trans
    (bytesOfTruncD m p width)

private theorem loadShift (m : Mem) (p : Address) (shift : Nat)
    (width : shift / 8 < 8) (aligned : shift % 8 = 0) :
    (m.readSize .q p >>> shift).setWidth 8 = m.read (p + BitVec.ofNat 64 (shift/8)) := by
  have h : shift = 8 * (shift / 8) := by omega
  exact (congrArg (fun n : Nat => (m.readSize .q p >>> n).setWidth 8) h).trans
    (bytesOfLoaded m p width (Nat.le_refl 8))

private theorem addressByte {os base family s} (e : Entry os base family s) (i : Fin 32) :
    (outputMemory os family s).read (s.regs.rsi + BitVec.ofNat 64 i.val) =
      ((expectedBytes os family (buffers s) s.mem.read)[i.val]?.getD 0).toBitVec := by
  have hi := i.isLt
  have outside : Within s.regs.rsi 32 (s.regs.rsi + BitVec.ofNat 64 i.val) := ⟨i.val, hi, rfl⟩
  unfold outputMemory
  rw [storeLength_away e _ _ _ outside]
  clear outside
  cases i with
  | mk byte hi =>
    change _ = ((expectedBytes os family (buffers s) s.mem.read)[byte]?.getD 0).toBitVec
    have range : byte = 0 ∨ byte = 1 ∨ byte = 2 ∨ byte = 3 ∨ byte = 4 ∨ byte = 5 ∨
        byte = 6 ∨ byte = 7 ∨ byte = 8 ∨ byte = 9 ∨ byte = 10 ∨ byte = 11 ∨
        byte = 12 ∨ byte = 13 ∨ byte = 14 ∨ byte = 15 ∨ byte = 16 ∨ byte = 17 ∨
        byte = 18 ∨ byte = 19 ∨ byte = 20 ∨ byte = 21 ∨ byte = 22 ∨ byte = 23 ∨
        byte = 24 ∨ byte = 25 ∨ byte = 26 ∨ byte = 27 ∨ byte = 28 ∨ byte = 29 ∨
        byte = 30 ∨ byte = 31 := by omega
    cases os <;> cases family <;>
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [headerMemory, clearMemory, OS.noConfusion, if_pos rfl, if_neg (by decide : OS.linux ≠ .macos),
        if_neg (by decide : OS.windows ≠ .macos)] at *
    all_goals
      try simp (disch := decide) only [storeLiteral, storeBaseLiteral, storeOffsets, storeAtBase, Size.bytes, Nat.reduceAdd,
        Nat.reduceSub, Nat.reduceMul, if_pos, if_neg, true_and, false_and,
        and_false, if_true, if_false]
    all_goals
      simp only [expectedBytes, buffers, nativeAddress, portAt, ethPort]
    all_goals
      simp (disch := decide) only [headerList, ipList, nativeLength, nativeFamily, if_pos, if_neg,
        List.cons_append, List.nil_append, List.take, List.replicate, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, UInt8.toBitVec_ofBitVec]
    all_goals
      try simp (disch := decide) only [portByte0, portByte1, truncShift, loadShift,
        BitVec.add_assoc]
    all_goals first | rfl | decide +kernel

private theorem byteResult {os base family s} (e : Entry os base family s) :
    ByteResult os family (buffers s) s.mem.read (returned os base family s).mem.read := by
  refine ⟨addressByte e, lenByte e, ?_⟩
  intro p nonOutput nonLength
  have frame := frame_length (framePayload os base family s) (BitVec.ofNat 64 (nativeLength family))
  change Frame s ((afterPayload os base family s).mem.writeSize .q s.regs.rdx _) at frame
  rw [output_eq os base family s] at frame
  exact frame p (fun writes => writes.elim nonOutput nonLength)

/-- Kernel-checked fetched execution and the platform-native output contract. -/
theorem verified : Expected := by
  intro os base family s entry
  exact ⟨returned os base family s, fetchedReturn entry, byteResult entry, normal entry⟩

end Quic.ShellSockaddr.X86_64

#print axioms Quic.ShellSockaddr.X86_64.verified
