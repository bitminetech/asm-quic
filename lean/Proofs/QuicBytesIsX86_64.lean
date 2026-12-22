import Expected.QuicBytesIsX86_64
import X86.Theorems

namespace Quic.BytesIs.X86_64

open X86
open Quic.Equal (Address address)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

private theorem addressAdd (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem fetchAt (base : Address) (s : Cpu) (off : Nat) (bytes : List UInt8) (op : Instr)
    (loaded : HasImage base s.mem) (pc : s.rip = address base off)
    (bound : off + bytes.length ≤ image.length)
    (row : rows.find? (fun row => row.1 == off) = some (off, bytes, op))
    (exactBytes : (image.drop off).take bytes.length = bytes) :
    fetch base s = some op := by
  have mapped : (List.range bytes.length).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (image.drop off).take bytes.length := by
    have length : bytes.length ≤ image.length - off := by omega
    apply List.ext_getElem
    · simp [Nat.min_eq_left length]
    · intro j h _
      have jw : j < bytes.length := by simpa using h
      have inside : off+j < image.length := by omega
      simp [pc, addressAdd, loaded _ inside, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem inside]
  have offset : (s.rip - base).toNat = off := by
    rw [pc]
    have cancel : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
    have limit : off < 2^64 := by change off + bytes.length ≤ 33 at bound; omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  unfold fetch
  rw [offset, row]
  simp [mapped, exactBytes]

private theorem stepAt {base s t u es e} (off : Nat) (bytes : List UInt8) (op : Instr)
    (loaded : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base off)
    (bound : off + bytes.length ≤ image.length)
    (row : rows.find? (fun row => row.1 == off) = some (off, bytes, op))
    (exactBytes : (image.drop off).take bytes.length = bytes)
    (exec : step op s = t) (obs : observation op s = e)
    (rest : Executes base es t u) : Executes base (e :: es) s u := by
  rw [← obs]
  apply Executes.next live (fetchAt base s off bytes op loaded pc bound row exactBytes)
  rwa [exec]

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

private theorem compareZero (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  bv_omega

private theorem writeFrame (m : Mem) (base a value : Val) (n : Nat)
    (outside : ∀ i, i < n → a ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read a = m.read a := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : a ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → a ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

private theorem preserveReturn {base : Address} {s : Cpu} (e : Entry base s) :
    (s.mem.writeSize .q s.regs.r8 0).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro i hi
  apply writeFrame
  intro j hj same
  exact e.stackApart j hj i hi same.symm

private def stage (s : Cpu) (r : GPR) (val pc : Val) := (s.setReg .q r val).setRip pc

private def cleared (s : Cpu) : Cpu := s.undefBit.2

private theorem xorStep (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      {cleared s with
        rip := s.rip + 2
        regs := {s.regs with rax := 0}
        flags := Flags.logic .d 0 s.undefBit.1 s.flags} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, Cpu.undefBit, cleared]

private def zeroed (s : Cpu) (pc : Val) : Cpu :=
  {cleared s with
    rip := pc
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags}

def PrefixWithDF : Prop :=
  ∀ base s, Entry base s →
    if count s = extent s then
      ∃ t, Executes base (prefixTrace base s ++ takeTailTrace base) s t ∧
        t.rip = tailPC base ∧ t.ms = none ∧ t.mem = s.mem ∧
        t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rdx ∧
        t.regs.rdx = s.regs.rsi ∧ t.regs.rcx = s.regs.r8 ∧ t.regs.rsp = s.regs.rsp ∧
        ambient t = ambient s ∧ t.flags.df = s.flags.df
    else
      ∃ t, Executes base (prefixTrace base s ++ returnTrace base s) s t ∧
        t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.regs.rax = 0 ∧
        t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem.writeSize .q s.regs.r8 0 ∧
        ambient t = ambient s ∧ t.flags.df = s.flags.df

theorem prefixWithDF : PrefixWithDF := by
  intro base s entry
  let a := stage s .rax (count s) (address base 3)
  let b := (a.setFlags (Flags.sub .q (count s) (extent s) s.flags)).setRip (address base 6)
  have start {u es} (tail : Executes base es b u) :
      Executes base ([event base 0 3 (some (s.regs.rsi, 8)), event base 3 3 (some (s.regs.rcx, 8))] ++ es) s u := by
    have p : s.rip = address base 0 := by simpa [address] using entry.pc
    refine stepAt 0 [0x48,0x8b,0x06] _ entry.image entry.live p (by decide) rfl rfl (t := a) ?_ ?_ ?_
    · simp [a, stage, count, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip,
        Ea.addr, Ea.offset, Regs.get, entry.pc, address]
    · simp [observation, Equal.X86_64.observation, event, p, Ea.addr, Ea.offset, Regs.get]
    refine stepAt (s := a) 3 [0x48,0x3b,0x01] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := b) ?_ ?_ tail
    · simp [a, b, stage, extent, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setReg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView, Value.trunc,
      Size.mask, allOnes, addressAdd, address, BitVec.add_assoc]
    · simp [a, stage, observation, event, Ea.addr, Ea.offset, Regs.get, Cpu.setRip,
        Cpu.setReg, Regs.set, Value.writeView]
  by_cases same : count s = extent s
  · rw [if_pos same]
    let c := b.setRip (address base 8)
    let d := stage c .rax s.regs.rsi (address base 11)
    let f := stage d .rsi s.regs.rdx (address base 14)
    let g := stage f .rdx s.regs.rsi (address base 17)
    let h := stage g .rcx s.regs.r8 (address base 20)
    let k := zeroed h (address base 22)
    let t := k.setRip (tailPC base)
    refine ⟨t, ?_, rfl, entry.live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply start
    refine stepAt (s := b) 6 [0x75,0x13] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := c) ?_ rfl ?_
    · simp [a, b, c, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, Cpu.setRip,
        Cpu.setFlags, Cc.eval, compareZero, same, addressAdd, address]
      bv_omega
    refine stepAt (s := c) 8 [0x48,0x89,0xf0] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := d) ?_ rfl ?_
    · simp [a, b, c, d, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
        Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, allOnes, Cpu.setFlags, address, BitVec.add_assoc]
    refine stepAt (s := d) 11 [0x48,0x89,0xd6] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := f) ?_ rfl ?_
    · simp [a, b, c, d, f, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
        Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, allOnes, Cpu.setFlags, address, BitVec.add_assoc]
    refine stepAt (s := f) 14 [0x48,0x89,0xc2] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := g) ?_ rfl ?_
    · simp [a, b, c, d, f, g, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
        Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, allOnes, Cpu.setFlags, address, BitVec.add_assoc]
    refine stepAt (s := g) 17 [0x4c,0x89,0xc1] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := h) ?_ rfl ?_
    · simp [a, b, c, d, f, g, h, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
        Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, allOnes, Cpu.setFlags, address, BitVec.add_assoc]
    refine stepAt (s := h) 20 [0x31,0xc0] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := k) ?_ rfl ?_
    · have nextPC : h.rip + (2 : Val) = address base 22 := by
        change address base 20 + 2#64 = address base 22
        simp [address, BitVec.add_assoc]
      rw [xorStep h entry.live, nextPC]
      rfl
    refine stepAt (s := k) 22 [0xe9,0x05,0xe3,0xff,0xff] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := t) ?_ rfl (.stop _)
    have target : k.rip + 5#64 + 18446744073709544197#64 = tailPC base := by
      change address base 22 + 5#64 + 18446744073709544197#64 = tailPC base
      unfold address tailPC
      bv_omega
    simp [t, step, Cpu.stopped, show k.ms = none from entry.live, Cpu.setRipChecked, Cpu.setRip,
      Op.lockIllegal, target, entry.tail]
  · rw [if_neg same]
    let c := b.setRip (address base 27)
    let d := zeroed c (address base 29)
    let f := {d with rip := address base 32, mem := s.mem.writeSize .q s.regs.r8 0}
    let t := {f with rip := s.mem.readSize .q s.regs.rsp, regs := {f.regs with rsp := s.regs.rsp + 8}}
    refine ⟨t, ?_, rfl, entry.live, rfl, rfl, rfl, rfl, rfl⟩
    apply start
    refine stepAt (s := b) 6 [0x75,0x13] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := c) ?_ rfl ?_
    · have target : address base 6 + 2#64 + 19#64 = address base 27 := by
        unfold address
        bv_omega
      have hit : canonical (address base 27) = true := entry.mismatch
      simp [a, b, c, stage, step, Cpu.stopped, entry.live, Op.lockIllegal, Cpu.setRip,
        Cpu.setFlags, Cc.eval, compareZero, same, Cpu.setRipChecked, target, hit]
    refine stepAt (s := c) 27 [0x31,0xc0] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := d) ?_ rfl ?_
    · have nextPC : c.rip + (2 : Val) = address base 29 := by
        change address base 27 + 2#64 = address base 29
        simp [address, BitVec.add_assoc]
      rw [xorStep c entry.live, nextPC]
      rfl
    refine stepAt (s := d) 29 [0x49,0x89,0x00] _ entry.image entry.live rfl
      (by decide) rfl rfl (t := f) ?_ ?_ ?_
    · simp [a, b, c, d, f, stage, zeroed, cleared, Cpu.undefBit, Oracle.draw,
        step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
        Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes, Cpu.setFlags, Cpu.setReg, Regs.set, address, BitVec.add_assoc]
    · simp [a, b, c, d, stage, zeroed, cleared, Cpu.undefBit, Oracle.draw, observation,
        Equal.X86_64.observation, event, Ea.addr, Ea.offset, Regs.get, Cpu.setRip, Cpu.setFlags,
        Cpu.setReg, Regs.set, Value.writeView]
    have image : HasImage base f.mem := by
      intro i hi
      change i < 33 at hi
      change (s.mem.writeSize .q s.regs.r8 0).read (address base i) = _
      rw [show (s.mem.writeSize .q s.regs.r8 0).read (address base i) =
          s.mem.read (address base i) from
        writeFrame s.mem s.regs.r8 (address base i) 0 8
          (fun j hj eq => entry.codeApart j hj i hi eq.symm)]
      exact entry.image i hi
    refine stepAt (s := f) 32 [0xc3] _ image entry.live rfl
      (by decide) rfl rfl (t := t) ?_ rfl (.stop _)
    have target : f.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := preserveReturn entry
    have valid : canonical (f.mem.readSize .q s.regs.rsp) = true := by rw [target]; exact entry.ret
    simp [t, step, Cpu.stopped, show f.ms = none from entry.live, Op.lockIllegal, Cpu.setReg,
      Cpu.readMem, Regs.get, Regs.set, Value.writeView, target, valid, entry.ret, show f.regs.rsp = s.regs.rsp from rfl]

theorem checkedPrefix : PrefixExpected := by
  intro base s entry
  have h := prefixWithDF base s entry
  by_cases eq : count s = extent s
  · rw [if_pos eq] at h ⊢
    obtain ⟨t,a,b,c,d,f,g,i,j,k,m,_⟩ := h
    exact ⟨t,a,b,c,d,f,g,i,j,k,m⟩
  · rw [if_neg eq] at h ⊢
    obtain ⟨t,a,b,c,d,f,g,i,_⟩ := h
    exact ⟨t,a,b,c,d,f,g,i⟩

end Quic.BytesIs.X86_64
