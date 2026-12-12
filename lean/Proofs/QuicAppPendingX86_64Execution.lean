import Proofs.QuicAppPendingX86_64Decode

namespace Quic.AppPending.X86_64

open X86

set_option linter.unusedSimpArgs false

private def readWord (s : Cpu) (r : GPR) (off : Val) : Val :=
  s.mem.readSize .q (s.regs.get r + off)

private theorem step_load (s : Cpu) (live : s.ms = none) (dst src : GPR) (displacement : Val)
    (width : Nat) :
    step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := displacement}), width⟩ s =
      {s with regs := s.regs.set dst (readWord s src displacement), rip := s.rip + BitVec.ofNat 64 width} := by
  have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  simp [readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, mask, BitVec.add_comm]

private theorem address_add (base : Val) (offset width : Nat) :
    address base offset + BitVec.ofNat 64 width = address base (offset + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem take {base : Val} {s q t : Cpu} {offset n : Nat} {instruction : Instr}
    (live : s.ms = none) (loaded : Loaded base s.mem) (fit : offset < 2^64)
    (pc : s.rip = address base offset)
    (decoded : decode (image.drop offset) = some instruction)
    (effect : step instruction s = q)
    (rest : ExactSteps base n q t) : ExactSteps base (n + 1) s t :=
  .next live ((fetch_site loaded pc fit).trans decoded) (effect.symm ▸ rest)

/-- The fetched argument loads leave the original state pointer in RDI,
compute the connection pointer in RSI and load the selector into RDX. -/
theorem fetched_arguments (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 0) :
    ∃ t, ExactSteps base 3 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.rip = address base 9 ∧
      t.regs = {s.regs with rsi := s.regs.rdi + readWord s .rsi 0, rdx := readWord s .rdx 0} := by
  let q := {s with regs := s.regs.set .rsi (readWord s .rsi 0), rip := address base 3}
  let u := step ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩ q
  let t := {u with regs := u.regs.set .rdx (readWord s .rdx 0), rip := address base 9}
  have op0 : step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = q := by
    rw [step_load s live .rsi .rsi 0 3, entry, ← show BitVec.ofNat 64 3 = 3#64 from rfl, address_add]
  have factsU : u.mem = s.mem ∧ u.ms = none ∧ u.rip = address base 6 ∧
      u.regs = {s.regs with rsi := s.regs.rdi + readWord s .rsi 0} := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [u, q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_allOnes,
      Flags.addResult, mask, address] <;> bv_omega
  obtain ⟨memU, liveU, pcU, regsU⟩ := factsU
  have op2 : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩ u = t := by
    rw [step_load u liveU .rdx .rdx 0 3, pcU, ← show BitVec.ofNat 64 3 = 3#64 from rfl, address_add]
    have same : readWord u .rdx 0 = readWord s .rdx 0 := by simp [readWord, memU, regsU, Regs.get]
    rw [same]
  refine ⟨t, ?_, liveU, memU, rfl, ?_⟩
  · exact take live loaded (by decide) entry (by decide +kernel) op0 <|
      take live loaded (by decide) rfl (by decide +kernel) rfl <|
        take liveU (memU.symm ▸ loaded) (by decide) pcU (by decide +kernel) op2 <| .done _
  · change u.regs.set .rdx (readWord s .rdx 0) = _
    rw [regsU]
    rfl

private theorem branch_effect (s : Cpu) (live : s.ms = none) (condition : Cc)
    (disp : Val) (len : Nat) (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc condition disp, len⟩ s =
      {s with rip := s.rip + BitVec.ofNat 64 len + (if condition.eval s.flags then disp else 0)} := by
  cases h : condition.eval s.flags <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
      h, canonicalTarget]

theorem fetched_mode (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 9)
    (canonicalCode : canonical (address base 44) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.rdx = 0 then 44 else 14) := by
  let q := step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 12 ∧ q.flags.zf = (s.regs.rdx == 0) := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, entry,
      Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, mask,
      BitVec.and_self, address_add]
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if s.regs.rdx = 0 then 44 else 14)}
  have link : q.rip + BitVec.ofNat 64 2 + 30 = address base 44 := by
    rw [pcQ, address_add]
    exact address_add base 14 30
  have op : step ⟨.jcc .e 30, 2⟩ q = t := by
    rw [branch_effect q liveQ .e 30 2 (link.symm ▸ canonicalCode)]
    have condition : Cc.eval .e q.flags = (s.regs.rdx == 0) := zfQ
    rw [condition]
    by_cases zero : s.regs.rdx = 0
    · have z : (s.regs.rdx == 0) = true := beq_iff_eq.mpr zero
      simp only [z, if_true, link, t, zero, beq_self_eq_true]
    · have z : (s.regs.rdx == 0) = false := by simpa using zero
      simp only [z, Bool.false_eq_true, if_false, BitVec.add_zero, t, zero]
      have next : q.rip + 2#64 + 0 = address base 14 := by rw [pcQ]; unfold address; bv_omega
      rw [next]
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

private theorem branch_not_equal (base : Val) (q : Cpu) (live : q.ms = none)
    {offset width next target : Nat} {delta : Val}
    (here : q.rip = address base offset)
    (destination : address base offset + BitVec.ofNat 64 width + delta = address base target)
    (fallthrough : offset + width = next)
    (canonicalExit : canonical (address base target) = true) :
    step ⟨.jcc .ne delta, width⟩ q =
      {q with rip := address base (if q.flags.zf then next else target)} := by
  have canonical : X86.canonical (q.rip + BitVec.ofNat 64 width + delta) = true := by
    rw [here, destination]
    exact canonicalExit
  rw [branch_effect q live .ne delta width canonical, here]
  cases zf : q.flags.zf
  · simp only [Cc.eval, zf, Bool.not_false, if_true, Bool.false_eq_true, if_false, destination]
  · simp only [Cc.eval, zf, Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_zero,
      if_true, address_add, fallthrough, show ∀ v : Val, v + 0 = v from BitVec.add_zero]

private theorem word_equal (a b : Val) : (a - b == 0) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem fetched_connection_state (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 14)
    (canonicalExit : canonical (address base 276) = true) :
    let active := readWord s .rsi 8 == 2
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if active then 25 else 276) := by
  intro active
  let q := step ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 2), 5⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 19 ∧ q.flags.zf = active := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, active, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Ea.addr,
      Ea.offset, entry, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, mask, word_equal, address_add]
    exact word_equal _ _
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if active then 25 else 276)}
  have op : step ⟨.jcc .ne 251, 6⟩ q = t := by
    rw [branch_not_equal base q liveQ (target := 276) pcQ (by unfold address; bv_omega) (show 19 + 6 = 25 from rfl)
      canonicalExit, zfQ]
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

private theorem gate_mask (flags : Val) :
    flags &&& 6 &&& 4294967295#64 = flags &&& 6 := by
  rw [BitVec.and_assoc]
  rfl

private theorem gate_clears_high (flags : Val) :
    flags &&& 4294967295#64 &&& 6 &&& 4294967295#64 &&& 4294967295#64 = flags &&& 6 := by
  simp only [BitVec.and_assoc]
  rfl

private theorem ready_compare (flags : Val) :
    (((flags &&& 6 &&& 4294967295#64) - 2 &&& 4294967295#64 &&& 4294967295#64) == 0) =
      (flags &&& 6 == 2) := by
  rw [gate_mask, BitVec.and_assoc]
  change (((flags &&& 6) - 2) &&& 4294967295#64 == 0) = (flags &&& 6 == 2)
  generalize h : flags &&& 6 = selected
  have fit : selected.toNat < 8 := by
    rw [← h, BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide : 6 < 2^3)
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
  change ((((2^64 - 2) + selected.toNat) % 2^64) &&& (2^32 - 1)) = 0 ↔ selected.toNat = 2
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem fetched_application_flags (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 25)
    (canonicalExit : canonical (address base 276) = true) :
    let flags := readWord s .rsi 1336
    let ready := flags &&& 6 == 2
    ∃ t, ExactSteps base 4 s t ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rax := flags &&& 6} ∧
      t.rip = address base (if ready then 44 else 276) := by
  intro flags ready
  let q := {s with regs := s.regs.set .rax flags, rip := address base 32}
  let u := step ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩ q
  let v := step ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩ u
  let t := {v with rip := address base (if ready then 44 else 276)}
  have op : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 1336}), 7⟩ s = q := by
    rw [step_load s live .rax .rsi 1336 7, entry]
    exact congrArg (fun rip => {s with regs := s.regs.set .rax flags, rip}) (address_add base 25 7)
  have factsU : u.mem = s.mem ∧ u.ms = none ∧ u.rip = address base 35 ∧
      u.regs = {s.regs with rax := flags &&& 6} := by
    simp [u, q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, address_add]
    exact gate_clears_high flags
  obtain ⟨memU, liveU, pcU, regsU⟩ := factsU
  have factsV : v.mem = s.mem ∧ v.ms = none ∧ v.rip = address base 38 ∧
      v.regs = {s.regs with rax := flags &&& 6} ∧ v.flags.zf = ready := by
    simp [v, step, Cpu.stopped, liveU, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, regsU, memU,
      pcU, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, address_add, ready]
    exact ready_compare flags
  obtain ⟨memV, liveV, pcV, regsV, zfV⟩ := factsV
  have branch : step ⟨.jcc .ne 232, 6⟩ v = t := by
    rw [branch_not_equal base v liveV (target := 276) pcV (by unfold address; bv_omega) (show 38 + 6 = 44 from rfl)
      canonicalExit, zfV]
  refine ⟨t, ?_, liveV, memV, regsV, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) op <|
    take live loaded (by decide) rfl (by decide +kernel) rfl <|
      take liveU (memU.symm ▸ loaded) (by decide) pcU (by decide +kernel) rfl <|
        take liveV (memV.symm ▸ loaded) (by decide) pcV (by decide +kernel) branch <| .done _

theorem fetched_control_flags (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 44)
    (canonicalExit : canonical (address base 266) = true) :
    let pending := readWord s .rsi 72 &&& 0x61c0 != 0
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if pending then 266 else 58) := by
  intro pending
  let q := step ⟨.bin .test .q (.mem {base := some .rsi, disp := 72}) (.imm 0x61c0), 8⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 52 ∧ q.flags.zf = !pending := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, pending, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Ea.addr,
      Ea.offset, entry, Flags.logic, Flags.fromResult, Value.isZero, Cpu.undefBit,
      Value.trunc, Size.mask, mask, address_add, bne]
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if pending then 266 else 58)}
  have op : step ⟨.jcc .ne 208, 6⟩ q = t := by
    rw [branch_not_equal base q liveQ (target := 266) pcQ (by unfold address; bv_omega)
      (show 52 + 6 = 58 from rfl) canonicalExit, zfQ]
    cases verdict : pending <;> simp [t, verdict]
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

theorem fetched_retire_control (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 58)
    (canonicalExit : canonical (address base 266) = true) :
    let pending := readWord s .rsi 224 != -1
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if pending then 266 else 72) := by
  intro pending
  let q := step ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 224}) (.imm (-1)), 8⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 66 ∧ q.flags.zf = !pending := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, pending, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Ea.addr,
      Ea.offset, entry, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, mask, word_equal, address_add, bne]
    exact word_equal _ _
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if pending then 266 else 72)}
  have op : step ⟨.jcc .ne 194, 6⟩ q = t := by
    rw [branch_not_equal base q liveQ (target := 266) pcQ (by unfold address; bv_omega)
      (show 66 + 6 = 72 from rfl) canonicalExit, zfQ]
    cases verdict : pending <;> simp [t, verdict]
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

theorem fetched_stream_setup (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 72) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.rip = address base 86 ∧
      t.regs = {s.regs with rdi := s.regs.rdi + readWord s .rdi 928, r8 := readWord s .rsi 2184} := by
  let q := step ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdi, disp := 928}), 7⟩ s
  let t := {q with regs := q.regs.set .r8 (readWord s .rsi 2184), rip := address base 86}
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.rip = address base 79 ∧
      q.regs = {s.regs with rdi := s.regs.rdi + readWord s .rdi 928} := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, entry, Flags.addResult,
      Value.trunc, Value.writeView, Size.mask, mask, address_add]
  obtain ⟨memQ, liveQ, pcQ, regsQ⟩ := simplify
  have op : step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 2184}), 7⟩ q = t := by
    rw [step_load q liveQ .r8 .rsi 2184 7, pcQ]
    have same : readWord q .rsi 2184 = readWord s .rsi 2184 := by simp [readWord, memQ, regsQ, Regs.get]
    rw [same]
    exact congrArg (fun rip => {q with regs := q.regs.set .r8 (readWord s .rsi 2184), rip})
      (address_add base 79 7)
  refine ⟨t, ?_, liveQ, memQ, rfl, ?_⟩
  · exact take live loaded (by decide) entry (by decide +kernel) rfl <|
      take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _
  · change q.regs.set .r8 (readWord s .rsi 2184) = _
    rw [regsQ]
    rfl

#print axioms fetched_arguments
#print axioms fetched_mode
#print axioms fetched_connection_state
#print axioms fetched_application_flags
#print axioms fetched_control_flags
#print axioms fetched_retire_control
#print axioms fetched_stream_setup

end Quic.AppPending.X86_64
