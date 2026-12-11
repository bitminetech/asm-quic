import Expected.QuicEqualX86_64
import Proofs.QuicEqualReference
import X86.Theorems

namespace Quic.Equal.X86_64
open X86 Registered
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem addressAdd (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem fetchAt (base : Address) (s : Cpu) (off width : Nat) (op : Instr)
    (loaded : HasImage base s.mem) (pc : s.rip = address base off)
    (widthIs : widthAt off = width)
    (bound : off + width ≤ image.length) (decoded : decode ((image.drop off).take width) = some op) :
    fetch base s = some op := by
  have mapped : (List.range width).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (image.drop off).take width := by
    have length : width ≤ image.length - off := by omega
    apply List.ext_getElem
    · as_aux_lemma =>
      simp [Nat.min_eq_left length]
    · intro j h _
      have jw : j < width := by simpa using h
      have inside : off+j < image.length := by omega
      simp [pc, addressAdd, loaded _ inside, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem inside]
  unfold fetch
  have offset : (s.rip - base).toNat = off := by
    rw [pc]
    have cancel : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
    have limit : off < 2^64 := by simp [image] at bound; omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  rw [offset, widthIs]
  dsimp only
  rw [mapped]
  exact decoded

private theorem stepAt {base s t u events event} (off : Nat)
    (img : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base off)
    (bound : off + widthAt off ≤ image.length)
    (decoded : decode ((image.drop off).take (widthAt off)) = some (opAt off))
    (eq : step (opAt off) s = t)
    (seen : observation (opAt off) s = event)
    (tail : Executes base events t u) : Executes base (event :: events) s u := by
  rw [← seen]
  apply Executes.next live (fetchAt base s off _ _ img pc rfl bound decoded)
  rwa [eq]

private theorem appendExec {base s t u events next}
    (first : Executes base events s t) (rest : Executes base next t u) :
    Executes base (events ++ next) s u := by
  induction first with
  | stop => exact rest
  | next live fetched _ ih => exact .next live fetched (ih rest)

private def afterEntry (base : Address) (s : Cpu) : Cpu :=
  {s with rip := address base 9, regs := {s.regs with rdx := s.mem.readSize .q s.regs.rdx, r8 := 0}}

private theorem entrySteps (base : Address) (s : Cpu) (h : Entry base s) :
    Executes base (entryTrace base s) s (afterEntry base s) := by
  let a := {s with rip := address base 3, regs := {s.regs with rdx := s.mem.readSize .q s.regs.rdx}}
  have rip : s.rip = address base 0 := by simpa [address] using h.pc
  change Executes base (_ :: _ :: []) s _
  refine stepAt 0 h.image h.live rip (by decide) rfl (t := a) ?_ ?_ ?_
  · as_aux_lemma =>
    simp [opAt, a, step, Cpu.stopped, h.live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg,
        Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, h.pc, address]
  · as_aux_lemma =>
    simp [opAt, observation, atOffset, widthAt, Ea.addr, Ea.offset, Regs.get, rip]
  · refine stepAt (s := a) 3 h.image h.live rfl (by decide) rfl (t := afterEntry base s) ?_ rfl (.stop _)
    simp [opAt, a, afterEntry, step, Cpu.stopped, h.live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, addressAdd, address]
    bv_omega

private theorem and64 (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem mask8 (v : Address) : v &&& 255#64 = (v.setWidth 8).setWidth 64 := by
  rw [show 255#64 = (BitVec.allOnes 8).setWidth 64 by decide, BitVec.and_setWidth_allOnes 56 8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  simp

private theorem mask32 (v : Address) : v &&& 4294967295#64 = (v.setWidth 32).setWidth 64 := by
  rw [show 4294967295#64 = (BitVec.allOnes 32).setWidth 64 by decide, BitVec.and_setWidth_allOnes 32 32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  simp

private def branchFlags (s : Cpu) (pc : Address) : Cpu :=
  let (af, after) := s.undefBit
  {after with rip := pc, flags := Flags.logic .q s.regs.rdx af s.flags}

private theorem testCount (s : Cpu) (live : s.ms = none) :
    step (opAt 9) s = branchFlags s (address s.rip 3) := by
  simp [opAt, branchFlags, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Value.trunc, Size.mask, Cpu.undefBit, Oracle.draw, address, and64]

private theorem testZero (s : Cpu) (pc : Address) :
    (branchFlags s pc).flags.zf = (s.regs.rdx == 0#64) := by
  simp [branchFlags, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    Cpu.undefBit, Oracle.draw, and64]

private def firstByte (s : Cpu) := s.mem.read s.regs.rdi
private def secondByte (s : Cpu) := s.mem.read s.regs.rsi

private def afterIteration (base : Address) (s : Cpu) : Cpu :=
  let x := (firstByte s ^^^ secondByte s).setWidth 64
  let y := reduce (getAcc s) (firstByte s) (secondByte s)
  let a := branchFlags s (address base 12)
  let (afXor, b) := a.undefBit
  let (afOr, c) := b.undefBit
  let logic := Flags.logic .d y afOr (Flags.logic .d x afXor a.flags)
  let incA := Flags.inc .q s.regs.rdi logic
  let incB := Flags.inc .q s.regs.rsi incA
  {c with
    rip := address base 9
    flags := Flags.dec .q s.regs.rdx incB
    regs := {s.regs with
      rax := x, r9 := (secondByte s).setWidth 64, r8 := y,
      rdi := address s.regs.rdi 1, rsi := address s.regs.rsi 1, rdx := s.regs.rdx - 1}}

private theorem jumpStep (s : Cpu) (live : s.ms = none) (d : Val)
    (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jmp (.rel d), 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, valid]

private theorem loopJump (base : Address) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = address base 36) (target : canonical (address base 9) = true) :
    step (opAt 36) s = {s with rip := address base 9} := by
  have jump : s.rip + 2#64 + (-29 : Val) = address base 9 := by
    rw [pc]
    change base + 36#64 + 2#64 + (-29 : Val) = base + 9#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step ⟨.jmp (.rel (-29)), 2⟩ s = _
  rw [jumpStep s live _ (by rw [jump]; exact target), jump]

private theorem iterationSteps (base : Address) (s : Cpu) (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = address base 9) (more : s.regs.rdx ≠ 0#64)
    (target : canonical (address base 9) = true) :
    Executes base (iteration base s.regs.rdi s.regs.rsi) s (afterIteration base s) := by
  let t := branchFlags s (address base 12)
  let b := {t with rip := address base 14}
  let c := {b with rip := address base 17, regs := {b.regs with rax := (firstByte s).setWidth 64}}
  let d := {c with rip := address base 21, regs := {c.regs with r9 := (secondByte s).setWidth 64}}
  let x := (firstByte s ^^^ secondByte s).setWidth 64
  let y := reduce (getAcc s) (firstByte s) (secondByte s)
  let e := {d.undefBit.2 with
    rip := address base 24
    regs := {d.regs with rax := x}
    flags := Flags.logic .d x d.undefBit.1 d.flags}
  let f := {e.undefBit.2 with
    rip := address base 27
    regs := {e.regs with r8 := y}
    flags := Flags.logic .d y e.undefBit.1 e.flags}
  let g := {f with
    rip := address base 30
    regs := {f.regs with rdi := address s.regs.rdi 1}
    flags := Flags.inc .q s.regs.rdi f.flags}
  let h := {g with
    rip := address base 33
    regs := {g.regs with rsi := address s.regs.rsi 1}
    flags := Flags.inc .q s.regs.rsi g.flags}
  let last := {afterIteration base s with rip := address base 36}
  have tz : t.flags.zf = false := by rw [testZero]; simp [more]
  have step9 : Executes base [atOffset base 9] s (t) := by
    as_aux_lemma =>
      refine stepAt (s := s) 9 img live pc (by decide) rfl (t := t) ?_ ?_ (.stop _)
      · rw [testCount s live, pc, addressAdd]
      · simpa [opAt, observation, atOffset, widthAt] using pc
  have step12 : Executes base [atOffset base 12] t (b) := by
    as_aux_lemma =>
      refine stepAt (s := t) 12 img live rfl (by decide) rfl (t := b) ?_ rfl (.stop _)
      · as_aux_lemma =>
        simp [opAt, b, step, Cpu.stopped, show t.ms = none from live,
            Op.lockIllegal, Cc.eval, tz, Cpu.setRip, show t.rip = address base 12 from rfl, addressAdd, address]
        bv_omega
  have step14 : Executes base [atOffset base 14 (some (s.regs.rdi, 1))] b (c) := by
    as_aux_lemma =>
      refine stepAt (s := b) 14 img live rfl (by decide) rfl (t := c) ?_ ?_ (.stop _)
      · as_aux_lemma =>
        simp [opAt, b, c, t, branchFlags, step, Cpu.stopped, live, Op.lockIllegal,
            Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
            Ea.addr, Ea.offset, Value.zext, Value.writeView, Value.trunc, Size.mask,
            Mem.readSize, Mem.readN, firstByte, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
      · as_aux_lemma =>
        simp [opAt, observation, atOffset, b, t, branchFlags, widthAt, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step17 : Executes base [atOffset base 17 (some (s.regs.rsi, 1))] c (d) := by
    as_aux_lemma =>
      refine stepAt (s := c) 17 img live rfl (by decide) rfl (t := d) ?_ ?_ (.stop _)
      · as_aux_lemma =>
        simp [opAt, c, d, b, t, branchFlags, step, Cpu.stopped, live, Op.lockIllegal,
            Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
            Ea.addr, Ea.offset, Value.zext, Value.writeView, Value.trunc, Size.mask,
            Mem.readSize, Mem.readN, secondByte, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
      · as_aux_lemma =>
        simp [opAt, observation, atOffset, c, b, t, branchFlags, widthAt, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step21 : Executes base [atOffset base 21] d (e) := by
    as_aux_lemma =>
      refine stepAt (s := d) 21 img live rfl (by decide) rfl (t := e) ?_ rfl (.stop _)
      · as_aux_lemma =>
        simp [opAt, e, x, d, c, b, t, branchFlags, step, Cpu.stopped, live,
            Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
            Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc,
            Value.writeView, Size.mask, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step24 : Executes base [atOffset base 24] e (f) := by
    as_aux_lemma =>
      refine stepAt (s := e) 24 img live rfl (by decide) rfl (t := f) ?_ rfl (.stop _)
      · as_aux_lemma =>
        simp [opAt, f, y, e, x, d, c, b, t, branchFlags, reduce, getAcc,
            step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
            Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set,
            Value.trunc, Value.writeView, Size.mask, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step27 : Executes base [atOffset base 27] f (g) := by
    as_aux_lemma =>
      refine stepAt (s := f) 27 img live rfl (by decide) rfl (t := g) ?_ rfl (.stop _)
      · as_aux_lemma =>
        simp [opAt, g, f, e, d, c, b, t, branchFlags, step, Cpu.stopped,
            live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
            Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc, Value.writeView,
            Size.mask, Flags.addResult, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step30 : Executes base [atOffset base 30] g (h) := by
    as_aux_lemma =>
      refine stepAt (s := g) 30 img live rfl (by decide) rfl (t := h) ?_ rfl (.stop _)
      · as_aux_lemma =>
        simp [opAt, h, g, f, e, d, c, b, t, branchFlags, step, Cpu.stopped,
            live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
            Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc, Value.writeView,
            Size.mask, Flags.addResult, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc]
  have step33 : Executes base [atOffset base 33] h (last) := by
    refine stepAt (s := h) 33 img live rfl (by decide) rfl (t := last) ?_ rfl (.stop _)
    ·
      simp [opAt, last, afterIteration, h, g, f, e, d, c, b, t, x, y, branchFlags, step,
          Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
          Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc, Value.writeView,
          Size.mask, Flags.subResult, address, Cpu.undefBit, Oracle.draw, and64, mask8, mask32, BitVec.add_assoc, BitVec.setWidth_xor]
  have step36 : Executes base [atOffset base 36] last (afterIteration base s) := by
    as_aux_lemma =>
      refine stepAt (s := last) 36 img live rfl (by decide) rfl (t := afterIteration base s) ?_ rfl (.stop _)
      calc
        step (opAt 36) last = {last with rip := address base 9} :=
          loopJump base last live rfl target
        _ = afterIteration base s := rfl
  exact (appendExec step9 (appendExec step12 (appendExec step14 (appendExec step17 (appendExec step21 (appendExec step24 (appendExec step27 (appendExec step30 (appendExec step33 step36)))))))))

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
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)


private theorem retStep (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (opAt 67) s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [opAt, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem branchTaken (s : Cpu) (live : s.ms = none) (cc : Cc) (d : Val)
    (yes : cc.eval s.flags = true) (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jcc cc d, 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, yes, valid]

private theorem moveZero (s : Cpu) (live : s.ms = none) (dst : GPR) (length : Nat) :
    step ⟨.mov .d (.reg dst) (.imm 0), length⟩ s =
      {s with regs := s.regs.set dst 0, rip := address s.rip length} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, Size.mask, address]

private theorem compareZero (s : Cpu) (live : s.ms = none) :
    step (opAt 43) s = {s with rip := address s.rip 4, flags := Flags.sub .d (getAcc s) 0 s.flags} := by
  simp [opAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, address, getAcc, Value.trunc,
    Size.mask, mask32]

private theorem cmpZF (x : Address) (fl : Flags) :
    (Flags.sub .d ((x.setWidth 32).setWidth 64) 0 fl).zf = (x.setWidth 32 == 0#32) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc,
    Size.mask, mask32, BitVec.setWidth_setWidth_of_le]
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]

private theorem setEqual (s : Cpu) (live : s.ms = none) (zero : s.regs.rax = 0) :
    step (opAt 47) s = {s with
      rip := address s.rip 3
      regs := {s.regs with rax := if s.flags.zf then 1 else 0}} := by
  cases z : s.flags.zf <;> simp [opAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.writeOperand, Cpu.setReg, Regs.get, Regs.set, Cpu.setRip, Cc.eval, address,
    Value.writeView, Value.trunc, Size.mask, zero, z]

private theorem storeEqual (s : Cpu) (live : s.ms = none) :
    step (opAt 50) s = {s with
      rip := address s.rip 3
      mem := s.mem.writeSize .q s.regs.rcx s.regs.rax} := by
  simp [opAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset,
    Regs.get, Cpu.setRip, address, Value.trunc, Size.mask, and64]

private theorem scrubEquality (s : Cpu) (live : s.ms = none) :
    step (opAt 65) s = {s with
      rip := address s.rip 2
      regs := {s.regs with rax := 0}, flags := scrubFlags s.flags} := by
  simp [opAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Regs.get, Regs.set,
    Cpu.setFlags, Cpu.setRip, address, Value.trunc, Value.writeView, Size.mask,
    Flags.sub, Flags.fromResult, Flags.subCF, Flags.subResult, Flags.subOF,
    Value.uval, Value.isZero, Value.msb, Flags.auxCarry, Value.parity8, scrubFlags]


private def resultWord (s : Cpu) : Address := if getAcc s = 0 then 1 else 0

private def afterConclusion (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    rip := s.mem.readSize .q s.regs.rsp
    regs := {s.regs with rax := 0, r8 := 0, r9 := 0, rsp := s.regs.rsp + 8}
    flags := scrubFlags s.flags
    mem := s.mem.writeSize .q s.regs.rcx (resultWord s)}

private theorem conclusionSteps (base : Address) (s : Cpu) (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = address base 9) (done : s.regs.rdx = 0)
    (exitTarget : canonical (address base 38) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (codeApart : ∀ i, i < 8 → ∀ j, j < 68 → address s.regs.rcx i ≠ address base j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rcx i ≠ address s.regs.rsp j) :
    Executes base (conclusion base s.regs.rcx s.regs.rsp) s (afterConclusion s) := by
  let t := branchFlags s (address base 12)
  let b := {t with rip := address base 38}
  let c := {b with rip := address base 43, regs := {b.regs with rax := 0}}
  let d := {c with rip := address base 47, flags := Flags.sub .d (getAcc s) 0 c.flags}
  let e := {d with rip := address base 50, regs := {d.regs with rax := resultWord s}}
  let f := {e with rip := address base 53, mem := s.mem.writeSize .q s.regs.rcx (resultWord s)}
  let g := {f with rip := address base 59, regs := {f.regs with r8 := 0}}
  let h := {g with rip := address base 65, regs := {g.regs with r9 := 0}}
  let k := {afterConclusion s with rip := address base 67, regs := {h.regs with rax := 0}}
  have writeImage : HasImage base f.mem := by
    intro j hj
    have bound : j < 68 := hj
    rw [show f.mem = s.mem.writeSize .q s.regs.rcx (resultWord s) from rfl]
    rw [writeOutput_frame _ _ _ _ (fun i hi => (codeApart i hi j bound).symm)]
    exact img j hj
  have writeStack : k.mem.readSize .q k.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    exact output_preserves_return _ _ _ _ (fun i j hi hj => (stackApart j hj i hi).symm)
  have st9 : Executes base [atOffset base 9] s t := by
    refine stepAt 9 img live pc (by decide) rfl (t := t) ?_ ?_ (.stop _)
    · rw [testCount s live, pc, addressAdd]
    · simpa [opAt, observation, atOffset, widthAt] using pc
  have st12 : Executes base [atOffset base 12] t b := by
    refine stepAt (s := t) 12 img live rfl (by decide) rfl (t := b) ?_ rfl (.stop _)
    have dest : t.rip + 2#64 + (24 : Val) = address base 38 := by
      change address (address (address base 12) 2) 24 = _
      simp only [addressAdd]
    have tz : Cc.eval .e t.flags = true := by
      change (branchFlags s (address base 12)).flags.zf = true
      rw [testZero, done]
      rfl
    change step ⟨.jcc .e 24, 2⟩ t = b
    rw [branchTaken t live _ _ tz (by rw [dest]; exact exitTarget), dest]
  have st38 : Executes base [atOffset base 38] b c := by
    refine stepAt (s := b) 38 img live rfl (by decide) rfl (t := c) ?_ rfl (.stop _)
    change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ b = c
    rw [moveZero b live]
    simp only [b, c, Regs.set, addressAdd]
  have st43 : Executes base [atOffset base 43] c d := by
    refine stepAt (s := c) 43 img live rfl (by decide) rfl (t := d) ?_ rfl (.stop _)
    rw [compareZero c live]
    simp only [c, d, addressAdd]
    rfl
  have st47 : Executes base [atOffset base 47] d e := by
    refine stepAt (s := d) 47 img live rfl (by decide) rfl (t := e) ?_ rfl (.stop _)
    rw [setEqual d live rfl]
    have eq : d.flags.zf = (getAcc s == 0#64) := by
      change (Flags.sub .d (getAcc s) 0 c.flags).zf = _
      rw [getAcc, cmpZF]
      rw [Bool.eq_iff_iff]
      simp [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    rw [eq]
    simp only [e, d, addressAdd, resultWord, beq_iff_eq]
    rfl
  have st50 : Executes base [atOffset base 50 none (some (s.regs.rcx, 8))] e f := by
    refine stepAt (s := e) 50 img live rfl (by decide) rfl (t := f) ?_ ?_ (.stop _)
    · rw [storeEqual e live]
      simp only [e, f, addressAdd]
      rfl
    · simp [opAt, observation, atOffset, widthAt, Ea.addr, Ea.offset, Regs.get,
        e, d, c, b, t, branchFlags, Cpu.undefBit, Oracle.draw]
  have st53 : Executes base [atOffset base 53] f g := by
    refine stepAt (s := f) 53 writeImage live rfl (by decide) rfl (t := g) ?_ rfl (.stop _)
    change step ⟨.mov .d (.reg .r8) (.imm 0), 6⟩ f = g
    rw [moveZero f live]
    simp only [f, g, Regs.set, addressAdd]
  have st59 : Executes base [atOffset base 59] g h := by
    refine stepAt (s := g) 59 writeImage live rfl (by decide) rfl (t := h) ?_ rfl (.stop _)
    change step ⟨.mov .d (.reg .r9) (.imm 0), 6⟩ g = h
    rw [moveZero g live]
    simp only [g, h, Regs.set, addressAdd]
  have st65 : Executes base [atOffset base 65] h k := by
    refine stepAt (s := h) 65 writeImage live rfl (by decide) rfl (t := k) ?_ rfl (.stop _)
    rw [scrubEquality h live]
    simp only [k, afterConclusion, h, g, f, e, d, c, b, t, branchFlags, addressAdd,
      scrubFlags, Flags.sub, Flags.fromResult, Cpu.undefBit, Oracle.draw]
    rfl
  have st67 : Executes base [atOffset base 67 (some (s.regs.rsp, 8))] k (afterConclusion s) := by
    refine stepAt (s := k) 67 writeImage live rfl (by decide) rfl (t := afterConclusion s) ?_ rfl (.stop _)
    rw [retStep k live (by rw [writeStack]; exact returnTarget), writeStack]
    rfl
  exact appendExec st9 (appendExec st12 (appendExec st38 (appendExec st43 (appendExec st47
    (appendExec st50 (appendExec st53 (appendExec st59 (appendExec st65 st67))))))))


private structure LoopReady (base : Address) (s : Cpu) (n : Nat) : Prop where
  pc : s.rip = address base 9
  live : s.ms = none
  image : HasImage base s.mem
  count : s.regs.rdx.toNat = n
  loopTarget : canonical (address base 9) = true
  exitTarget : canonical (address base 38) = true
  target : canonical (s.mem.readSize .q s.regs.rsp) = true
  codeApart : ∀ i, i < 8 → ∀ j, j < 68 → address s.regs.rcx i ≠ address base j
  stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rcx i ≠ address s.regs.rsp j

private theorem matchedZero (m : ByteMemory) (a b : Address) : matched m a b 0 := by
  intro i ilt
  omega

private theorem iterAcc (base : Address) (s : Cpu) :
    getAcc (afterIteration base s) = reduce (getAcc s) (firstByte s) (secondByte s) := by
  change ((reduce (getAcc s) (firstByte s) (secondByte s)).setWidth 32).setWidth 64 = _
  simp [reduce, getAcc, BitVec.setWidth_or, BitVec.setWidth_setWidth_of_le]

private theorem loopRun (base : Address) (s : Cpu) (n : Nat) (h : LoopReady base s n) :
    ∃ out, Executes base (loopTrace base s.regs.rdi s.regs.rsi s.regs.rcx s.regs.rsp n) s out ∧
      out.rip = s.mem.readSize .q s.regs.rsp ∧ out.ms = none ∧
      out.regs.rax = 0 ∧ out.regs.rdx = 0 ∧ out.regs.r8 = 0 ∧ out.regs.r9 = 0 ∧
      out.regs.rdi = address s.regs.rdi n ∧ out.regs.rsi = address s.regs.rsi n ∧
      out.regs.rsp = s.regs.rsp + 8 ∧ out.regs.rcx = s.regs.rcx ∧
      out.flags = scrubFlags s.flags ∧ ambient out = ambient s ∧
      out.oracle.bits = s.oracle.bits ∧ out.oracle.cursor = s.oracle.cursor + 3*n + 1 ∧
      out.mem = s.mem.writeSize .q s.regs.rcx
        (if getAcc s = 0 ∧ matched s.mem.read s.regs.rdi s.regs.rsi n then 1 else 0) := by
  classical
  induction n generalizing s with
  | zero =>
    have done : s.regs.rdx = 0 := BitVec.eq_of_toNat_eq h.count
    refine ⟨afterConclusion s, conclusionSteps base s h.image h.live h.pc done h.exitTarget
      h.target h.codeApart h.stackApart, ?_⟩
    simp [afterConclusion, Cpu.undefBit, Oracle.draw, h.live, done, address, resultWord,
      matchedZero, ambient, stableRegs]
  | succ n ih =>
    let next := afterIteration base s
    have more : s.regs.rdx ≠ 0 := by
      intro zero
      have count := h.count
      simp [zero] at count
    have down : next.regs.rdx.toNat = n := by
      change (s.regs.rdx - 1).toNat = n
      rw [BitVec.toNat_sub]
      have bound := s.regs.rdx.isLt
      have count := h.count
      change (2^64 - 1 + s.regs.rdx.toNat) % 2^64 = n
      rw [show 2^64 - 1 + s.regs.rdx.toNat = 2^64 + n by omega]
      simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    have again : LoopReady base next n :=
      ⟨rfl, h.live, h.image, down, h.loopTarget, h.exitTarget, h.target, h.codeApart, h.stackApart⟩
    obtain ⟨out, run, ret, live, rax, rdx, r8, r9, rdi, rsi, rsp, rcx, flags, frame, oracle, time, mem⟩ :=
      ih next again
    have nextA : next.regs.rdi = address s.regs.rdi 1 := rfl
    have nextB : next.regs.rsi = address s.regs.rsi 1 := rfl
    have nextRc : next.regs.rcx = s.regs.rcx := rfl
    have nextSp : next.regs.rsp = s.regs.rsp := rfl
    have nextMem : next.mem = s.mem := rfl
    have nextFlags : scrubFlags next.flags = scrubFlags s.flags := rfl
    have nextFrame : ambient next = ambient s := rfl
    have nextOracle : next.oracle.bits = s.oracle.bits := rfl
    have nextTime : next.oracle.cursor = s.oracle.cursor + 1 + 1 + 1 := rfl
    rw [nextA, nextB, nextRc, nextSp] at run
    rw [nextA, addressNext, Nat.add_comm 1 n] at rdi
    rw [nextB, addressNext, Nat.add_comm 1 n] at rsi
    rw [nextTime] at time
    have same : (getAcc next = 0 ∧
        matched next.mem.read next.regs.rdi next.regs.rsi n) ↔
        getAcc s = 0 ∧ matched s.mem.read s.regs.rdi s.regs.rsi (n + 1) := by
      rw [show getAcc next = _ from iterAcc base s, nextMem, nextA, nextB, reduction, matchedNext, and_assoc]
      rfl
    refine ⟨out, appendExec (iterationSteps base s h.image h.live h.pc more h.loopTarget) run,
      ret, live, rax, rdx, r8, r9, rdi, rsi, rsp, rcx, flags.trans nextFlags, frame.trans nextFrame,
      oracle.trans nextOracle, by omega, ?_⟩
    simpa only [same] using mem

private theorem loopLength (base a b output stack : Address) (n : Nat) :
    (loopTrace base a b output stack n).length = 10 * n + 10 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.length_append, ih]
    change 10 + (10 * n + 10) = 10 * (n + 1) + 10
    omega

theorem fetchedCall : CallExpected := by
  classical
  intro base s entry
  let next := afterEntry base s
  let n := (s.mem.readSize .q s.regs.rdx).toNat
  have ready : LoopReady base next n :=
    ⟨rfl, entry.live, entry.image, rfl, entry.loopTarget, entry.exitTarget, entry.target,
      entry.codeApart, entry.stackApart⟩
  obtain ⟨out, run, ret, live, rax, rdx, r8, r9, rdi, rsi, rsp, rcx, flags, frame, oracle, cursor, mem⟩ :=
    loopRun base next n ready
  refine ⟨out, appendExec (entrySteps base s entry) run, ?_, ret, live, rax, rdx, r8, r9,
    rdi, rsi, rsp, rcx, flags, frame, oracle, cursor, ?_⟩
  · simp [traceAt, entryTrace, loopLength]
  · change out.mem = s.mem.writeSize .q s.regs.rcx
      (if span s.mem.read s.regs.rdi n = span s.mem.read s.regs.rsi n then 1 else 0)
    simpa [next, afterEntry, getAcc, spanEquality] using mem

end Quic.Equal.X86_64
