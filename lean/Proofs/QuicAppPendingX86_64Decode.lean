import Models.QuicAppPendingX86_64Decode

namespace Quic.AppPending.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000

set_option maxHeartbeats 6000000 in
theorem image_partition : sites.map (fun off => (decode (image.drop off)).map Instr.len) =
    widths.map some := by decide +kernel

theorem fetch_site {base : Val} {s : Cpu} {off : Nat}
    (loaded : Loaded base s.mem) (pc : s.rip = address base off) (fit : off < 2^64) :
    fetch base s = decode (image.drop off) := by
  have mapped : (List.range image.length).map
      (fun i => UInt8.ofBitVec (s.mem.read (address base i))) = image := by
    apply List.ext_getElem
    · simp
    · intro j hj localBound
      simp [List.getElem_map, List.getElem_range, loaded j localBound,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem localBound]
  unfold fetch
  rw [mapped, pc]
  have sub : address base off - base = BitVec.ofNat 64 off := by
    unfold address
    rw [BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

inductive ExactSteps (base : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : ExactSteps base 0 s s
  | next {s t : Cpu} {n off : Nat} {i : Instr}
      (running : s.ms = none) (loaded : Loaded base s.mem)
      (pc : s.rip = address base off) (fit : off < 2^64)
      (decoded : decode (image.drop off) = some i) (fetched : fetch base s = some i)
      (tail : ExactSteps base n (step i s) t) : ExactSteps base (n + 1) s t

theorem write_outside (m : Mem) (base addr value : Val) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ (by simpa using outside 0 (by omega))]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside (1 + i) (by omega)

private theorem image_after_write {base : Val} {s : Cpu} (loaded : Loaded base s.mem)
    (value : Val) (apart : ∀ i < image.length, ∀ j < 8,
      address base i ≠ s.regs.rcx + BitVec.ofNat 64 j) :
    Loaded base (s.mem.writeSize .q s.regs.rcx value) := by
  intro i hi
  change (s.mem.writeN s.regs.rcx value 8).read (address base i) = image[i]!.toBitVec
  rw [write_outside _ _ _ _ _ (apart i hi), loaded i hi]

private theorem storeOutput (s : Cpu) (running : s.ms = none) (value : Val) :
    step ⟨.mov .q (.mem {base := some .rcx}) (.imm value), 7⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rcx value, rip := s.rip + 7} := by
  have mask : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, mask]

private def zeroStatus (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  {q with flags := Flags.logic .d 0 af q.flags, regs := {q.regs with rax := 0}, rip := s.rip + 2}

private theorem zero_status (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = zeroStatus s := by
  simp [zeroStatus, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private theorem return_step (s : Cpu) (running : s.ms = none)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, dest, Value.writeView]

def exitOffset : Bool → Nat
  | true => 266
  | false => 276

/-- Both return paths fetch all three instructions from live memory, including
after the output store. The incoming stack return word is read and consumed. -/
theorem fetched_exit (base : Val) (pending : Bool) (s : Cpu)
    (loaded : Loaded base s.mem) (running : s.ms = none)
    (pc : s.rip = address base (exitOffset pending))
    (codeApart : ∀ i < image.length, ∀ j < 8, address base i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let value : Val := if pending then 1 else 0
    ∃ t, ExactSteps base 3 s t ∧
      t.mem = s.mem.writeSize .q s.regs.rcx value ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := 0} := by
  intro value
  let q := {s with mem := s.mem.writeSize .q s.regs.rcx value, rip := s.rip + 7}
  let u := zeroStatus q
  let t := {u with regs := {u.regs with rsp := u.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have loadedQ : Loaded base q.mem := image_after_write loaded value codeApart
  have qpc : q.rip = address base (exitOffset pending + 7) := by
    change s.rip + 7#64 = _
    rw [pc]
    simp [address, BitVec.add_assoc, BitVec.ofNat_add]
  have upc : u.rip = address base (exitOffset pending + 9) := by
    change q.rip + 2#64 = _
    rw [qpc]
    simp [address, BitVec.add_assoc, BitVec.ofNat_add]
  have loadedU : Loaded base u.mem := loadedQ
  have sameStack : u.mem.readSize .q u.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change (s.mem.writeSize .q s.regs.rcx value).readN s.regs.rsp 8 =
      s.mem.readN s.regs.rsp 8
    apply Mem.readN_congr
    intro i hi
    exact write_outside _ _ _ _ _ (stackApart i hi)
  have decoded0 : decode (image.drop (exitOffset pending)) =
      some ⟨.mov .q (.mem {base := some .rcx}) (.imm value), 7⟩ := by
    change decode (image.drop (exitOffset pending)) =
      some ⟨.mov .q (.mem {base := some .rcx}) (.imm (if pending then 1 else 0)), 7⟩
    cases pending <;> decide +kernel
  have decoded1 : decode (image.drop (exitOffset pending + 7)) =
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by
    cases pending <;> decide +kernel
  have decoded2 : decode (image.drop (exitOffset pending + 9)) = some ⟨.ret, 1⟩ := by
    cases pending <;> decide +kernel
  have h0 := (fetch_site loaded pc (by cases pending <;> decide)).trans decoded0
  have h1 := (fetch_site loadedQ qpc (by cases pending <;> decide)).trans decoded1
  have h2 := (fetch_site loadedU upc (by cases pending <;> decide)).trans decoded2
  have e0 := storeOutput s running value
  have e1 := zero_status q running
  have e2 : step ⟨.ret, 1⟩ u = t := by
    rw [return_step u running (sameStack.symm ▸ dest), sameStack]
  refine ⟨t, ?_, rfl, rfl, running, rfl⟩
  exact .next running loaded pc (by cases pending <;> decide) decoded0 h0
    (e0.symm ▸ (.next running loadedQ qpc (by cases pending <;> decide) decoded1 h1
    (e1.symm ▸ (.next running loadedU upc (by cases pending <;> decide) decoded2 h2
    (e2.symm ▸ .done t)))))

end Quic.AppPending.X86_64
