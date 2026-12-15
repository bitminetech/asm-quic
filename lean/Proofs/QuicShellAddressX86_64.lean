import Proofs.QuicShellAddressPort
import Expected.QuicShellAddressX86_64
import Std.Tactic.BVDecide

namespace Quic.ShellAddress.X86_64

open X86
open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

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
  let a := s.regs.rdx &&& 0xffff
  let value := ((a <<< 8) ||| (a >>> 8)) &&& 0xffff
  let (ofl, s) := s.undefBit
  { s with
    regs := s.regs.set .rdx ((s.regs.rdx &&& 0xffffffffffff0000) ||| value),
    flags := Flags.rotFlags .rol .w a value 8 8 ofl s.flags, rip := s.rip + 4 }

private theorem step_rot (s : Cpu) (live : s.ms = none) :
    step ⟨.rot .rol .w (.reg .rdx) (.imm8 8), 4⟩ s = rot s := by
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
  Within (buffers s).output 32 p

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
  exact within_slice hi fit

private theorem unchanged {s : Cpu} {m : Mem} (h : Frame s m) (size : Size) (p : Address)
    (disjoint : ∀ q, Within p size.bytes q → ¬ChangeAllowed s q) :
    m.readSize size p = s.mem.readSize size p := by
  apply Mem.readN_congr
  exact fun i hi => h _ (disjoint _ ⟨i, hi, rfl⟩)

private theorem input_unchanged {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) (size : Size) (off : Nat) (fit : off+size.bytes ≤ nativeLength family) :
    m.readSize size ((buffers s).input + BitVec.ofNat 64 off) =
    s.mem.readSize size ((buffers s).input + BitVec.ofNat 64 off) := by
  apply unchanged h
  rintro q ⟨i, hi, rfl⟩ touch
  have hin := within_slice (p := (buffers s).input) hi fit
  exact entry.extents.outputInput _ touch hin

private theorem stack_unchanged {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply unchanged h
  exact fun q hr touch => entry.outputStack q touch hr

private theorem memory_image {os base family s m} (entry : Entry os base family s)
    (h : Frame s m) : image os base m = bytes os := by
  rw [← entry.image]
  unfold image
  apply List.map_congr_left
  intro i hi
  have inside : Within base (bytes os).length (base + BitVec.ofNat 64 i) :=
    ⟨i, List.mem_range.mp hi, rfl⟩
  rw [h _ (fun touch => entry.extents.outputCode _ touch inside)]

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

private theorem addOffset (base : Address) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem store_out_zero (s : Cpu) (m : Mem) (h : Frame s m) (off : Nat)
    (fit : off+8 ≤ 32) : Frame s (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 off) 0) :=
  frame_output h off 0 .q fit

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

private def pcAt (base : Address) (offset : Nat) := base + BitVec.ofNat 64 offset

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



private def cmpSize (os : OS) := if os = .macos then Size.b else Size.w

private def cmpInstruction (os : OS) : Instr :=
  ⟨.bin .cmp (cmpSize os) (operand .rdi (familyOffset os))
    (.imm (BitVec.ofNat 64 (nativeFamily os .ipv6))),4⟩

private def cmpFlags (os : OS) (family : Family) (f : Flags) : Flags :=
  Flags.sub (cmpSize os) (BitVec.ofNat 64 (nativeFamily os family))
    (BitVec.ofNat 64 (nativeFamily os .ipv6)) f

private theorem cmpZF (os : OS) (family : Family) (f : Flags) :
    (cmpFlags os family f).zf = (family == .ipv6) := by
  cases os <;> cases family <;> rfl

private theorem doCmp (os : OS) (s : Cpu) (live : s.ms = none) (family : Family)
    (h : s.mem.readSize (cmpSize os) (s.regs.rdi + BitVec.ofNat 64 (familyOffset os)) =
      BitVec.ofNat 64 (nativeFamily os family)) :
    step (cmpInstruction os) s = { s with flags := cmpFlags os family s.flags, rip := s.rip+4 } := by
  cases os <;>
    simp [cmpInstruction, cmpFlags, cmpSize, familyOffset, operand, step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask,
      show ((0 : Int) : Address) = 0#64 from rfl, show ((1 : Int) : Address) = 1#64 from rfl] at *
  all_goals rw [h] <;> rfl

private def rawPort (s : Cpu) : Address :=
  Value.writeView .d s.regs.rdx (Value.zext .w (s.mem.readSize .w (s.regs.rdi+2)))

private theorem step_port (s : Cpu) (live : s.ms = none) :
    step ⟨.movx .zero .d .w .rdx (operand .rdi 2),4⟩ s =
      {s with regs := s.regs.set .rdx (rawPort s), rip := s.rip + 4} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, operand, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, rawPort,
    show ((2 : Int) : Address) = 2#64 from rfl]

private def portValue (s : Cpu) : Address :=
  (rot {s with regs := s.regs.set .rdx (rawPort s)}).regs.rdx

private def prefixTrace (os : OS) (b : Buffers) (base : Address) : List TraceEvent :=
  [(pcAt base 0, none, none), (pcAt base 2, none, some (b.output, 8)),
   (pcAt base 5, none, some (b.output+8, 8)), (pcAt base 9, none, some (b.output+16, 8)),
   (pcAt base 13, none, some (b.output+24, 8)), (pcAt base 17, some (b.input+2, 2), none),
   (pcAt base 21, none, none), (pcAt base 25, none, some (b.output+8, 8)),
   (pcAt base 29, some (b.input + BitVec.ofNat 64 (familyOffset os), familyWidth os), none), (pcAt base 33, none, none)]

private def familyEntry (_os : OS) (family : Family) : Nat :=
  match family with
  | .ipv6 => 49
  | .ipv4 => 35

private def afterPrefix (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let cleared := clear s
  let loaded := {cleared with regs := cleared.regs.set .rdx (rawPort s)}
  let reversed := rot loaded
  { reversed with
    mem := (clearMemory s).writeSize .q (s.regs.rsi+8) (portValue s)
    rip := pcAt base (familyEntry os family)
    flags := cmpFlags os family reversed.flags }

private theorem replayPrefix {os base family s} (e : Entry os base family s) :
    Fetched os base s (prefixTrace (os : OS) (buffers s) base) (afterPrefix os base family s) := by
  let t1 := { (clear s) with rip := pcAt base 2 }
  let t2 := { t1 with mem := s.mem.writeSize .q s.regs.rsi 0, rip := pcAt base 5 }
  let t3 := { t2 with mem := t2.mem.writeSize .q (s.regs.rsi+8) 0, rip := pcAt base 9 }
  let t4 := { t3 with mem := t3.mem.writeSize .q (s.regs.rsi+16) 0, rip := pcAt base 13 }
  let t5 := { t4 with mem := t4.mem.writeSize .q (s.regs.rsi+24) 0, rip := pcAt base 17 }
  let t6 := { t5 with regs := t5.regs.set .rdx (rawPort s), rip := pcAt base 21 }
  let t7 := { (rot t6) with rip := pcAt base 25 }
  let t8 := { t7 with mem := t7.mem.writeSize .q (s.regs.rsi+8) (portValue s), rip := pcAt base 29 }
  let t9 := { t8 with flags := cmpFlags os family t8.flags, rip := pcAt base 33 }
  have fr2 : Frame s t2.mem := offset0 s _ (frame0 s)
  have fr3 : Frame s t3.mem := store_out_zero s _ fr2 8 (by decide)
  have fr4 : Frame s t4.mem := store_out_zero s _ fr3 16 (by decide)
  have fr5 : Frame s t5.mem := store_out_zero s _ fr4 24 (by decide)
  have fr8 : Frame s t8.mem := frame_output fr5 8 (portValue s) .q (by decide)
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
  have h5 : step ⟨.movx .zero .d .w .rdx (operand .rdi 2),4⟩ t5 = t6 := by
    rw [step_port t5 e.running]
    have same : rawPort t5 = rawPort s := by
      have rd : t5.mem.readSize .w (t5.regs.rdi+2) = s.mem.readSize .w (s.regs.rdi+2) :=
        input_unchanged e fr5 .w 2 (by cases family <;> decide)
      unfold rawPort
      rw [rd]
      rfl
    rw [same,show t5.rip + 4 = pcAt base 21 from addOffset base 17 4]
  have h6 : step ⟨.rot .rol .w (.reg .rdx) (.imm8 8), 4⟩ t6 = t7 := by
    rw [step_rot t6 e.running]
    have pc : (rot t6).rip = pcAt base 25 := by
      change pcAt base 21 + 4#64 = pcAt base 25
      exact addOffset base 21 4
    cases h : rot t6 <;> simp_all only [t7]
  have h7 : step ⟨.mov .q (operand .rsi 8) (.reg .rdx), 4⟩ t7 = t8 := by
    rw [step_store t7 _ _ _ _ _ e.running]
    rw [show t7.rip + BitVec.ofNat 64 4 = pcAt base 29 by rw [show t7.rip = pcAt base 25 from rfl, pcAt, addOffset]; rfl]
    rw [value_q]
    rfl
  have h8 : step (cmpInstruction os) t8 = t9 := by
    have same : t8.mem.readSize (cmpSize os) (t8.regs.rdi + BitVec.ofNat 64 (familyOffset os)) =
        BitVec.ofNat 64 (nativeFamily os family) :=
      (input_unchanged e fr8 (cmpSize os) (familyOffset os)
        (by cases os <;> cases family <;> decide)).trans e.familyBytes
    rw [doCmp os t8 e.running family same, show t8.rip + 4 = pcAt base 33 from addOffset base 29 4]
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
      rip := if (cmpFlags os family t8.flags).zf then
      pcAt base 35 + BitVec.ofNat 64 delta else pcAt base 35 } = _
    rw [cmpZF,show pcAt base 35 + BitVec.ofNat 64 delta = pcAt base (35+delta) by
      rw [pcAt, addOffset]; rfl, ← entry]
    cases family <;> rfl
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
  refine fetchedAt (t := t5) (u := t6) (i := ⟨.movx .zero .d .w .rdx (operand .rdi 2), 4⟩) e 17
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h5 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t6) (u := t7) (i := ⟨.rot .rol .w (.reg .rdx) (.imm8 8), 4⟩) e 21
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h6 ?_
  · rfl
  refine fetchedAt (t := t7) (u := t8) (i := ⟨.mov .q (operand .rsi 8) (.reg .rdx), 4⟩) e 25
    (by cases os <;> decide) fr5 e.running rfl (by cases os <;> decide +kernel) ?_ h7 ?_
  · simp [observe, operand, Ea.addr, Ea.offset, Regs.get, buffers,
      t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl] <;> rfl
  refine fetchedAt (t := t8) (u := t9) (i := cmpInstruction os) e 29
    (by cases os <;> decide) fr8 e.running rfl (by cases os <;> decide +kernel) ?_ h8 ?_
  · cases os <;> simp [observe, cmpInstruction, cmpSize, familyOffset, familyWidth, operand,
      Ea.addr, Ea.offset, Regs.get, buffers, t1,t2,t3,t4,t5,t6,t7,t8, clear, rot, Cpu.undefBit, Regs.set,
      show ((0 : Int) : Address) = 0#64 from rfl, show ((1 : Int) : Address) = 1#64 from rfl] <;> rfl
  exact fetchedAt (t := t9) (i := ⟨.jcc .e 14, 2⟩) e 33 (by cases os <;> decide)
    fr8 e.running rfl (by cases os <;> decide +kernel) rfl
    (done9 14 (by cases os <;> decide) rfl) (.done _)

private def putMem (t : Cpu) (m : Mem) (pc : Address) : Cpu := { t with mem := m, rip := pc }
private def putReg (t : Cpu) (r : GPR) (v pc : Address) : Cpu :=
  { t with regs := t.regs.set r v, rip := pc }

private theorem pcAdd (base : Address) (off len : Nat) :
    pcAt base off + BitVec.ofNat 64 len = pcAt base (off+len) := addOffset base off len

private def putTrace (base ptr : Address) (off n : Nat) : TraceEvent :=
  (pcAt base off, none, some (ptr, n))

private def getTrace (base ptr : Address) (off n : Nat) : TraceEvent :=
  (pcAt base off, some (ptr, n), none)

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
  apply frame_output (off := 8) (size := .q) _ (portValue s) (by decide)
  apply store_out_zero (off := 24) _ _ _ (by decide)
  apply store_out_zero (off := 16) _ _ _ (by decide)
  apply store_out_zero (off := 8) _ _ _ (by decide)
  exact offset0 s _ (frame0 s)


private def payloadSite (os : OS) (family : Family) := familyEntry os family + 7

private def afterHeader (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := afterPrefix os base family s
  putMem t (t.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 family.portableCode))
    (pcAt base (payloadSite os family))

private theorem frameHeader (os : OS) (base : Address) (family : Family) (s : Cpu) :
    Frame s (afterHeader os base family s).mem := by
  have hr := frame_output (framePrefix os family s base) 0
    (BitVec.ofNat 64 family.portableCode) .q (by decide)
  simpa [buffers, afterHeader, putMem] using hr

private theorem header {os base family s} (e : Entry os base family s) :
    Fetched os base (afterPrefix os base family s)
      [putTrace base s.regs.rsi (familyEntry os family) 8] (afterHeader os base family s) := by
  let t := afterPrefix os base family s
  have h := writeImmAt e t (framePrefix os family s base) e.running
    (familyEntry os family) 7 .rsi 0 .q (BitVec.ofNat 64 family.portableCode) rfl
    (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide +kernel)
  rw [show t.regs.get .rsi + ((0 : Int) : Address) = s.regs.rsi from BitVec.add_zero s.regs.rsi,
    value_q] at h
  exact h

private def payloadMemory (os : OS) (base : Address) (family : Family) (s : Cpu) : Mem :=
  let m := (afterHeader os base family s).mem
  match family with
  | .ipv4 => m.writeSize .d (s.regs.rsi+16) (Value.trunc .d (s.mem.readSize .d (s.regs.rdi+4)))
  | .ipv6 =>
    let m := m.writeSize .q (s.regs.rsi+16) (s.mem.readSize .q (s.regs.rdi+8))
    m.writeSize .q (s.regs.rsi+24) (s.mem.readSize .q (s.regs.rdi+16))

private def endOfPayload (os : OS) (family : Family) : Nat :=
  payloadSite os family + (if family = .ipv4 then 6 else 16)

private def payloadTrace (os : OS) (base : Address) (family : Family) (s : Cpu) : List TraceEvent :=
  let off := payloadSite os family
  match family with
  | .ipv4 => [getTrace base (s.regs.rdi+4) off 4, putTrace base (s.regs.rsi+16) (off+3) 4]
  | .ipv6 =>
    [getTrace base (s.regs.rdi+8) off 8, putTrace base (s.regs.rsi+16) (off+4) 8,
     getTrace base (s.regs.rdi+16) (off+8) 8, putTrace base (s.regs.rsi+24) (off+12) 8]

private def afterPayload (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := afterHeader os base family s
  let value := match family with
    | .ipv4 => Value.trunc .d (s.mem.readSize .d (s.regs.rdi+4))
    | .ipv6 => s.mem.readSize .q (s.regs.rdi+16)
  putMem (putReg t .rcx value t.rip) (payloadMemory os base family s) (pcAt base (endOfPayload os family))

private theorem trunc_d_twice (v : Address) : Value.trunc .d (Value.trunc .d v) = Value.trunc .d v := by
  simp [Value.trunc, Size.mask, BitVec.and_assoc]

private theorem replayIPv4 {os base s} (e : Entry os base .ipv4 s) :
    Fetched os base (afterHeader os base .ipv4 s) (payloadTrace os base .ipv4 s)
      (afterPayload os base .ipv4 s) := by
  let t := afterHeader os base .ipv4 s
  let off := payloadSite os .ipv4
  let v := Value.trunc .d (s.mem.readSize .d (s.regs.rdi+4))
  let u := putReg t .rcx v (pcAt base (off+3))
  have fr := frameHeader os base .ipv4 s
  have same : t.mem.readSize .d (s.regs.rdi+4) = s.mem.readSize .d (s.regs.rdi+4) :=
    input_unchanged e fr .d 4 (by decide)
  have loaded := readRegAt e t fr e.running off 3 .rdi .rcx 4 .d rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base t [getTrace base (s.regs.rdi+4) off 4]
    (putReg t .rcx (Value.trunc .d (t.mem.readSize .d (s.regs.rdi+4))) (pcAt base (off+3))) at loaded
  rw [same] at loaded
  have stored := writeRegAt e u fr e.running (off+3) 3 .rsi .rcx 16 .d rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u [putTrace base (s.regs.rsi+16) (off+3) 4]
    (putMem u (t.mem.writeSize .d (s.regs.rsi+16) (Value.trunc .d v)) (pcAt base (off+3+3))) at stored
  rw [show v = Value.trunc .d (s.mem.readSize .d (s.regs.rdi+4)) from rfl, trunc_d_twice] at stored
  exact loaded.append stored

private theorem replayIPv6 {os base s} (e : Entry os base .ipv6 s) :
    Fetched os base (afterHeader os base .ipv6 s) (payloadTrace os base .ipv6 s)
      (afterPayload os base .ipv6 s) := by
  let t := afterHeader os base .ipv6 s
  let off := payloadSite os .ipv6
  let v1 := s.mem.readSize .q (s.regs.rdi+8)
  let v2 := s.mem.readSize .q (s.regs.rdi+16)
  let u1 := putReg t .rcx v1 (pcAt base (off+4))
  let u2 := putMem u1 (t.mem.writeSize .q (s.regs.rsi+16) v1) (pcAt base (off+8))
  let u3 := putReg u2 .rcx v2 (pcAt base (off+12))
  have fr := frameHeader os base .ipv6 s
  have fr2 : Frame s u2.mem := frame_output fr 16 v1 .q (by decide)
  have same1 : t.mem.readSize .q (s.regs.rdi+8) = v1 :=
    input_unchanged e fr .q 8 (by decide)
  have same2 : u2.mem.readSize .q (s.regs.rdi+16) = v2 :=
    input_unchanged e fr2 .q 16 (by decide)
  have load1 := readRegAt e t fr e.running off 4 .rdi .rcx 8 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base t [getTrace base (s.regs.rdi+8) off 8]
    (putReg t .rcx (t.mem.readSize .q (s.regs.rdi+8)) (pcAt base (off+4))) at load1
  rw [same1] at load1
  have store1 := writeRegAt e u1 fr e.running (off+4) 4 .rsi .rcx 16 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u1 [putTrace base (s.regs.rsi+16) (off+4) 8]
    (putMem u1 (t.mem.writeSize .q (s.regs.rsi+16) (Value.trunc .q v1)) (pcAt base (off+8))) at store1
  rw [value_q] at store1
  have load2 := readRegAt e u2 fr2 e.running (off+8) 4 .rdi .rcx 16 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u2 [getTrace base (s.regs.rdi+16) (off+8) 8]
    (putReg u2 .rcx (u2.mem.readSize .q (s.regs.rdi+16)) (pcAt base (off+12))) at load2
  rw [same2] at load2
  have store2 := writeRegAt e u3 fr2 e.running (off+12) 4 .rsi .rcx 24 .q rfl
    (by cases os <;> decide) (by cases os <;> decide +kernel)
  change Fetched os base u3 [putTrace base (s.regs.rsi+24) (off+12) 8]
    (putMem u3 (u2.mem.writeSize .q (s.regs.rsi+24) (Value.trunc .q v2)) (pcAt base (off+16))) at store2
  rw [value_q] at store2
  have folded : (putMem u3 (u2.mem.writeSize .q (s.regs.rsi+24) v2)
      (pcAt base (off+16))) = afterPayload os base .ipv6 s := by
    simp [u3, u2, u1, afterPayload, putMem, putReg, Regs.set, payloadMemory, endOfPayload, off, t, v1, v2]
  rw [folded] at store2
  exact load1.append (store1.append (load2.append store2))

private theorem framePayload (os : OS) (base : Address) (family : Family) (s : Cpu) :
    Frame s (afterPayload os base family s).mem := by
  have fr := frameHeader os base family s
  cases family
  · exact frame_output fr 16 (Value.trunc .d (s.mem.readSize .d (s.regs.rdi+4))) .d (by decide)
  · exact frame_output
      (frame_output fr 16 (s.mem.readSize .q (s.regs.rdi+8)) .q (by decide))
      24 (s.mem.readSize .q (s.regs.rdi+16)) .q (by decide)


private def returned (os : OS) (base : Address) (family : Family) (s : Cpu) : Cpu :=
  let t := afterPayload os base family s
  { t with regs := {t.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp }

private theorem fetchedReturn {os base family s} (e : Entry os base family s) :
    Fetched os base s (expectedTrace os base family (buffers s) s.regs.rsp)
      (returned os base family s) := by
  have ret := retAt e (afterPayload os base family s) (framePayload os base family s)
    e.running (endOfPayload os family) rfl rfl (by cases os <;> cases family <;> decide)
    (by cases os <;> cases family <;> decide +kernel)
  have pre := (replayPrefix e).append (header e)
  cases family
  · exact (pre.append (replayIPv4 e)).append ret
  · exact (pre.append (replayIPv6 e)).append ret

private theorem normal {os base family s} (e : Entry os base family s) :
    NormalReturn s (returned os base family s) := by
  simp [NormalReturn, returned, ambient, afterPayload, afterHeader, afterPrefix, putMem, putReg,
    clear, rot, Cpu.undefBit, Regs.set, status, e.running, Flags.logic, Flags.fromResult,
    Flags.rotFlags, Flags.sub, cmpFlags]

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

private theorem storeOffsets (m : Mem) (p v : Address) (off i : Nat) (sz : Size)
    (hi : i < 32) (ho : off < 32) :
    (m.writeSize sz (p + BitVec.ofNat 64 off) v).read (p + BitVec.ofNat 64 i) =
    if off ≤ i ∧ i < off + sz.bytes then (v >>> (8*(i-off))).setWidth 8
    else m.read (p + BitVec.ofNat 64 i) := by
  apply writeSize_offsets
  · omega
  · cases sz <;> simp [Size.bytes] <;> omega

private theorem loadShift (m : Mem) (p : Address) (shift : Nat)
    (width : shift / 8 < 8) (aligned : shift % 8 = 0) :
    (m.readSize .q p >>> shift).setWidth 8 = m.read (p + BitVec.ofNat 64 (shift/8)) := by
  have h : shift = 8 * (shift / 8) := by omega
  exact (congrArg (fun n : Nat => (m.readSize .q p >>> n).setWidth 8) h).trans
    (bytesOfLoaded m p width (Nat.le_refl 8))


private theorem portOK (s : Cpu) :
    portValue s = (s.mem.read (s.regs.rdi+2) ++ s.mem.read (s.regs.rdi+3)).zeroExtend 64 := by
  simp only [portValue, rot, Cpu.undefBit, rawPort, Regs.set, Value.writeView, Value.zext,
    Value.trunc, Size.mask, Mem.readSize, Mem.readN, Size.bytes, BitVec.add_assoc,
    show ((2 : Address) + 1) = 3 from rfl]
  generalize s.mem.read (s.regs.rdi+2) = high
  generalize s.mem.read (s.regs.rdi+3) = low
  let u : BitVec 64 := ((low.zeroExtend 64 <<< (8 : Nat)) ||| high.zeroExtend 64) &&& 65535 &&& 4294967295
  have unpack (v : BitVec 8) : ((0#64 <<< (8 : Nat)) ||| v.setWidth 64) = v.setWidth 64 := by simp
  erw [unpack]
  change (u &&& 0xffffffffffff0000 ||| ((((u &&& 65535) <<< (8 : Nat)) |||
    ((u &&& 65535) >>> (8 : Nat))) &&& 65535)) = _
  unfold u
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.zeroExtend, BitVec.getElem_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem extractShift (v : BitVec 64) (n : Nat) :
    v.extractLsb' n 8 = (v >>> n).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_setWidth, hj]


private theorem byteResult {os base family s} (e : Entry os base family s) :
    ByteResult family (buffers s) s.mem.read (returned os base family s).mem.read := by
  refine ⟨?_,framePayload os base family s⟩
  rintro ⟨i,hi⟩
  change (payloadMemory os base family s).read (s.regs.rsi + BitVec.ofNat 64 i) =
    expectedByte family (buffers s) s.mem.read i
  let p := s.regs.rsi
  let a := s.regs.rdi
  let m := (clearMemory s).writeSize .q (p + BitVec.ofNat 64 8) (portValue s)
  let header := m.writeSize .q p (BitVec.ofNat 64 family.portableCode)
  have before (h : i < 16) :
      header.read (p + BitVec.ofNat 64 i) = expectedByte family (buffers s) s.mem.read i := by
    unfold header
    rw [storeAtBase _ _ _ _ _ (by omega), Size.bytes]
    unfold expectedByte
    by_cases lo : i < 8
    · rw [if_pos lo, if_pos lo, extractShift]
    · rw [if_neg lo, if_neg lo, if_pos h, portWord, extractShift]
      unfold m
      rw [storeOffsets _ _ _ 8 i .q hi (by decide),if_pos ⟨by omega,h⟩,portOK]
      rfl
  cases family
  · change (header.writeSize .d (p + BitVec.ofNat 64 16)
        (Value.trunc .d (s.mem.readSize .d (a+4)))).read (p + BitVec.ofNat 64 i) = _
    rw [storeOffsets _ _ _ 16 i .d hi (by decide)]
    by_cases early : i < 16
    · rw [if_neg (by simp only [Size.bytes]; omega)]
      exact before early
    simp only [expectedByte, ipSize, ipOffset, if_neg early, if_neg (show ¬i < 8 by omega)]
    by_cases hit : i < 20
    · rw [if_pos ⟨by omega,hit⟩,if_pos hit,bytesOfTruncD _ _ (by omega)]
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    rw [if_neg (by change ¬(16 ≤ i ∧ i < 16+4); omega),if_neg hit]
    unfold header
    rw [storeAtBase _ _ _ _ _ (by omega), Size.bytes,if_neg (show ¬i < 8 by omega)]
    unfold m
    rw [storeOffsets _ _ _ 8 i .q hi (by decide),if_neg (by simp only [Size.bytes]; omega)]
    unfold clearMemory
    rw [storeOffsets _ _ _ 24 i .q hi (by decide),Size.bytes]
    split
    · simp
    · rw [storeOffsets _ _ _ 16 i .q hi (by decide),if_pos ⟨by omega,by simp only [Size.bytes]; omega⟩]
      simp
  · change ((header.writeSize .q (p + BitVec.ofNat 64 16) (s.mem.readSize .q (a+8))).writeSize
        .q (p + BitVec.ofNat 64 24) (s.mem.readSize .q (a+16))).read (p + BitVec.ofNat 64 i) = _
    rw [storeOffsets _ _ _ 24 i .q hi (by decide)]
    by_cases early : i < 16
    · rw [if_neg (by simp only [Size.bytes]; omega),storeOffsets _ _ _ 16 i .q hi (by decide),if_neg (by simp only [Size.bytes]; omega)]
      exact before early
    simp only [expectedByte, ipSize, ipOffset, if_neg early, if_neg (show ¬i < 8 by omega),if_pos hi]
    by_cases high : 24 ≤ i
    · rw [if_pos ⟨high,hi⟩,loadShift _ _ _ (by omega) (by omega)]
      rw [show 8 + (i-16) = 16 + 8*(i-24)/8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · rw [if_neg (by simp only [Size.bytes]; omega),storeOffsets _ _ _ 16 i .q hi (by decide),
        if_pos ⟨by omega,by simp only [Size.bytes]; omega⟩,loadShift _ _ _ (by omega) (by omega)]
      rw [show 8*(i-16)/8 = i-16 by omega,BitVec.ofNat_add,BitVec.add_assoc]
      rfl

theorem verified : Expected := by
  intro os base family s e
  exact ⟨returned os base family s, fetchedReturn e, byteResult e, normal e⟩

#print axioms verified
end Quic.ShellAddress.X86_64
