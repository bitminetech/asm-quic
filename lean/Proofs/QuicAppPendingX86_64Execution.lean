import Proofs.QuicAppPendingX86_64Decode

namespace Quic.AppPending.X86_64

open X86

set_option linter.unusedSimpArgs false

def readWord (s : Cpu) (r : GPR) (off : Val) : Val :=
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
  .next live loaded pc fit decoded ((fetch_site loaded pc fit).trans decoded) (effect.symm ▸ rest)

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

theorem fetched_slot_sentinel (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 86)
    (canonicalExit : canonical (address base 276) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r8 = -1 then 276 else 96) := by
  let q := step ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 90 ∧ q.flags.zf = (s.regs.r8 == -1) := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, entry,
      Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
      mask, word_equal, address_add]
    exact word_equal _ _
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if s.regs.r8 = -1 then 276 else 96)}
  have link : q.rip + BitVec.ofNat 64 6 + 180 = address base 276 := by
    rw [pcQ, address_add]
    exact address_add base 96 180
  have op : step ⟨.jcc .e 180, 6⟩ q = t := by
    rw [branch_effect q liveQ .e 180 6 (link.symm ▸ canonicalExit)]
    have condition : Cc.eval .e q.flags = (s.regs.r8 == -1) := zfQ
    rw [condition]
    by_cases sentinel : s.regs.r8 = -1
    · simp only [sentinel, beq_self_eq_true, if_true, link, t]
    · have z : (s.regs.r8 == -1) = false := by simpa using sentinel
      simp only [z, Bool.false_eq_true, if_false, t, sentinel]
      have next : q.rip + 6#64 + 0 = address base 96 := by rw [pcQ]; unfold address; bv_omega
      rw [next]
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem fetched_slot_address (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 96) :
    let pointer := s.regs.rdi + s.regs.r8 * 352
    ∃ t, ExactSteps base 3 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.rip = address base 110 ∧
      t.regs = {s.regs with r9 := pointer, r8 := s.mem.readSize .q (pointer + 24)} := by
  intro pointer
  let q := step ⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩ s
  let u := step ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩ q
  let t := {u with regs := u.regs.set .r8 (s.mem.readSize .q (pointer + 24)), rip := address base 110}
  have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  have factsQ : q.mem = s.mem ∧ q.ms = none ∧ q.rip = address base 103 ∧
      q.regs = {s.regs with r9 := s.regs.r8 * 352} := by
    simp [q, step, Cpu.stopped, live, Op.lockIllegal, imulrEncodable, Cpu.readOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, mask, entry, address_add,
      show (Size.q != Size.b) = true by decide]
    exact scale_low _ _
  obtain ⟨memQ, liveQ, pcQ, regsQ⟩ := factsQ
  have factsU : u.mem = s.mem ∧ u.ms = none ∧ u.rip = address base 106 ∧
      u.regs = {s.regs with r9 := pointer} := by
    simp [u, pointer, step, Cpu.stopped, liveQ, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.addResult,
      mask, memQ, pcQ, regsQ, address_add, BitVec.add_comm]
    unfold address
    bv_omega
  obtain ⟨memU, liveU, pcU, regsU⟩ := factsU
  have op : step ⟨.mov .q (.reg .r8) (.mem {base := some .r9, disp := 24}), 4⟩ u = t := by
    rw [step_load u liveU .r8 .r9 24 4, pcU]
    have same : readWord u .r9 24 = s.mem.readSize .q (pointer + 24) := by
      simp [readWord, memU, regsU, Regs.get]
    rw [same]
    exact congrArg (fun rip => {u with regs := u.regs.set .r8 (s.mem.readSize .q (pointer + 24)), rip})
      (address_add base 106 4)
  refine ⟨t, ?_, liveU, memU, rfl, ?_⟩
  · exact take live loaded (by decide) entry (by decide +kernel) rfl <|
      take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) rfl <|
        take liveU (memU.symm ▸ loaded) (by decide) pcU (by decide +kernel) op <| .done _
  · change u.regs.set .r8 (s.mem.readSize .q (pointer + 24)) = _
    rw [regsU]
    rfl

private theorem branch_on (base : Val) (q : Cpu) (live : q.ms = none)
    {offset width fallthrough target : Nat} {disp : Val} {condition : Cc} (verdict : Bool)
    (here : q.rip = address base offset)
    (next : offset + width = fallthrough)
    (destination : address base offset + BitVec.ofNat 64 width + disp = address base target)
    (canonicalTarget : canonical (address base target) = true)
    (decision : condition.eval q.flags = verdict) :
    step ⟨.jcc condition disp, width⟩ q =
      {q with rip := address base (if verdict then target else fallthrough)} := by
  have canonical : X86.canonical (q.rip + BitVec.ofNat 64 width + disp) = true := by
    rw [here, destination]
    exact canonicalTarget
  rw [branch_effect q live condition disp width canonical, decision, here]
  cases verdict
  · simp only [Bool.false_eq_true, if_false, show ∀ v : Val, v + 0 = v from BitVec.add_zero,
      address_add, next]
  · simp only [if_true, destination]

theorem fetched_slot_id (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 110)
    (canonicalLoop : canonical (address base 86) = true) :
    let empty := readWord s .r9 32 == -1
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if empty then 86 else 117) := by
  intro empty
  let q := step ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.imm (-1)), 5⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 115 ∧ q.flags.zf = empty := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, empty, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Ea.addr,
      Ea.offset, entry, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, mask, word_equal, address_add]
    exact word_equal _ _
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if empty then 86 else 117)}
  have op : step ⟨.jcc .e (-31), 2⟩ q = t :=
    branch_on base q liveQ empty pcQ (show 115 + 2 = 117 from rfl)
      (by unfold address; bv_omega) canonicalLoop zfQ
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _

private theorem mask_d (word mask : Val) (fits : mask &&& 4294967295#64 = mask) :
    word &&& 4294967295#64 &&& mask &&& 4294967295#64 &&& 4294967295#64 =
      word &&& mask := by
  have low := (BitVec.and_comm (4294967295#64) mask).trans fits
  rw [BitVec.and_assoc word _ mask, low, BitVec.and_assoc word _ _, fits,
    BitVec.and_assoc word _ _, fits]

theorem fetched_slot_controls (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 117)
    (canonicalExit : canonical (address base 266) = true) :
    let flags := readWord s .r9 48
    let pending := flags &&& 0x600 != 0
    ∃ t, ExactSteps base 3 s t ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with r10 := flags} ∧
      t.rip = address base (if pending then 266 else 134) := by
  intro flags pending
  let q := {s with regs := s.regs.set .r10 flags, rip := address base 121}
  let u := step ⟨.bin .test .d (.reg .r10) (.imm 0x600), 7⟩ q
  let t := {u with rip := address base (if pending then 266 else 134)}
  have loadOp : step ⟨.mov .q (.reg .r10) (.mem {base := some .r9, disp := 48}), 4⟩ s = q := by
    rw [step_load s live .r10 .r9 48 4, entry]
    exact congrArg (fun rip => {s with regs := s.regs.set .r10 flags, rip}) (address_add base 117 4)
  have factsU : u.mem = s.mem ∧ u.ms = none ∧ u.rip = address base 128 ∧
      u.regs = {s.regs with r10 := flags} ∧ u.flags.zf = !pending := by
    simp [u, q, pending, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set,
      Value.trunc, Size.mask, Flags.logic, Flags.fromResult, Value.isZero, bne, address_add]
    rw [mask_d _ _ (by decide)]
  obtain ⟨memU, liveU, pcU, regsU, zfU⟩ := factsU
  have branch : step ⟨.jcc .ne 132, 6⟩ u = t := by
    apply branch_on base u liveU pending pcU (show 128 + 6 = 134 from rfl)
      (by unfold address; bv_omega) canonicalExit
    simp [Cc.eval, zfU]
  refine ⟨t, ?_, liveU, memU, regsU, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) loadOp <|
    take live loaded (by decide) rfl (by decide +kernel) rfl <|
      take liveU (memU.symm ▸ loaded) (by decide) pcU (by decide +kernel) branch <| .done _

theorem fetched_slot_mode (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 134)
    (canonicalHeuristic : canonical (address base 223) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.rdx = 0 then 223 else 139) := by
  let q := step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s
  have simplify : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.rip = address base 137 ∧ q.flags.zf = (s.regs.rdx == 0) := by
    have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, entry,
      Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, mask,
      BitVec.and_self, address_add]
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := simplify
  let t := {q with rip := address base (if s.regs.rdx == 0 then 223 else 139)}
  have op : step ⟨.jcc .e 84, 2⟩ q = t :=
    branch_on base q liveQ (s.regs.rdx == 0) pcQ (show 137 + 2 = 139 from rfl)
      (by unfold address; bv_omega) canonicalHeuristic zfQ
  refine ⟨t, ?_, liveQ, memQ, regsQ, ?_⟩
  · exact take live loaded (by decide) entry (by decide +kernel) rfl <|
      take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) op <| .done _
  · simp [t]

private theorem test_r10 (s : Cpu) (live : s.ms = none) (mask : Val)
    (fits : mask &&& 4294967295#64 = mask) :
    let t := step ⟨.bin .test .d (.reg .r10) (.imm mask), 7⟩ s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs ∧ t.rip = s.rip + 7 ∧
      t.flags.zf = (s.regs.r10 &&& mask == 0) := by
  intro t
  simp [t, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get,
    Value.trunc, Size.mask, Flags.logic, Flags.fromResult, Value.isZero, fits, mask_d _ _ fits]

private theorem fetched_r10_mask (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none)
    {offset target next : Nat} {disp mask : Val} {condition : Cc}
    (entry : s.rip = address base offset)
    (testFits : offset < 2^64) (branchFits : offset + 7 < 2^64)
    (maskFits : mask &&& 4294967295#64 = mask)
    (testDecode : decode (image.drop offset) = some ⟨.bin .test .d (.reg .r10) (.imm mask), 7⟩)
    (branchDecode : decode (image.drop (offset + 7)) = some ⟨.jcc condition disp, 2⟩)
    (nextPC : (offset + 7) + 2 = next)
    (targetPC : address base (offset + 7) + BitVec.ofNat 64 2 + disp = address base target)
    (canonicalTarget : canonical (address base target) = true)
    (sense : ∀ f, condition.eval f = if condition = .e then f.zf else !f.zf) :
    let verdict := if condition = .e then s.regs.r10 &&& mask == 0 else s.regs.r10 &&& mask != 0
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if verdict then target else next) := by
  intro verdict
  let q := step ⟨.bin .test .d (.reg .r10) (.imm mask), 7⟩ s
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := test_r10 s live mask maskFits
  have atBranch : q.rip = address base (offset + 7) := pcQ.trans (entry ▸ address_add base offset 7)
  let t := {q with rip := address base (if verdict then target else next)}
  have op : step ⟨.jcc condition disp, 2⟩ q = t := by
    apply branch_on base q liveQ verdict atBranch nextPC targetPC canonicalTarget
    rw [sense, zfQ]
    rfl
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded testFits entry testDecode rfl <|
    take liveQ (memQ.symm ▸ loaded) branchFits atBranch branchDecode op <| .done _

theorem fetched_stream_max_credit (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 139)
    (canonicalTarget : canonical (address base 157) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r10 &&& 4096 == 0 then 157 else 148) :=
  fetched_r10_mask (condition := .e) (disp := (9)) (target := 157) (next := 148)
    (mask := 4096) base s loaded live entry (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega)
    canonicalTarget (by intro f; rfl)

theorem fetched_stream_receive_closed (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 148)
    (canonicalTarget : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r10 &&& 256 == 0 then 266 else 157) :=
  fetched_r10_mask (condition := .e) (disp := (109)) (target := 266) (next := 157)
    (mask := 256) base s loaded live entry (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega)
    canonicalTarget (by intro f; rfl)

theorem fetched_stream_send_reset (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 157)
    (canonicalTarget : canonical (address base 86) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r10 &&& 2048 != 0 then 86 else 166) :=
  fetched_r10_mask (condition := .ne) (disp := (-80)) (target := 86) (next := 166)
    (mask := 2048) base s loaded live entry (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega)
    canonicalTarget (by intro f; rfl)

theorem fetched_stream_fin_lost (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 212)
    (canonicalTarget : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r10 &&& 128 != 0 then 266 else 221) :=
  fetched_r10_mask (condition := .ne) (disp := (45)) (target := 266) (next := 221)
    (mask := 128) base s loaded live entry (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega)
    canonicalTarget (by intro f; rfl)

theorem fetched_stream_heuristic_flags (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 223)
    (canonicalTarget : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.regs.r10 &&& 4224 != 0 then 266 else 232) :=
  fetched_r10_mask (condition := .ne) (disp := (34)) (target := 266) (next := 232)
    (mask := 4224) base s loaded live entry (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega)
    canonicalTarget (by intro f; rfl)

private theorem loadWordAt (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) {offset width : Nat} {dest src : GPR} {disp : Val}
    (entry : s.rip = address base offset) (fit : offset < 2^64)
    (decoded : decode (image.drop offset) =
      some ⟨.mov .q (.reg dest) (.mem {base := some src, disp := disp}), width⟩) :
    let t := {s with regs := s.regs.set dest (readWord s src disp), rip := address base (offset + width)}
    ExactSteps base 1 s t := by
  intro t
  have effect : step ⟨.mov .q (.reg dest) (.mem {base := some src, disp := disp}), width⟩ s = t := by
    rw [step_load s live dest src disp width, entry, address_add]
  exact take live loaded fit entry decoded effect (.done _)

private theorem compareMem (s : Cpu) (live : s.ms = none) (dst src : GPR) (disp : Val)
    (len : Nat) :
    let q := step ⟨.bin .cmp .q (.reg dst) (.mem {base := some src, disp := disp}), len⟩ s
    q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧ q.rip = s.rip + BitVec.ofNat 64 len ∧
      q.flags.zf = (s.regs.get dst == readWord s src disp) ∧
      q.flags.cf = decide (s.regs.get dst < readWord s src disp) := by
  intro q
  have mask (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  simp [q, readWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Flags.sub, Flags.fromResult, Flags.subResult, Flags.subCF, Value.isZero, Value.uval,
    Value.trunc, Size.mask, mask]
  exact ⟨word_equal _ _, Iff.rfl⟩

private theorem jumpAt (base : Val) (s : Cpu) (loaded : Loaded base s.mem) (live : s.ms = none)
    {offset target : Nat} {disp : Val} (entry : s.rip = address base offset)
    (fit : offset < 2^64)
    (decoded : decode (image.drop offset) = some ⟨.jmp (.rel disp), 2⟩)
    (compute : address base offset + 2 + disp = address base target)
    (canonicalTarget : canonical (address base target) = true) :
    ExactSteps base 1 s {s with rip := address base target} := by
  have effect : step ⟨.jmp (.rel disp), 2⟩ s = {s with rip := address base target} := by
    have addressEq : address base offset + 2#64 + disp = address base target := compute
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
      entry, addressEq, canonicalTarget]
  exact take live loaded fit entry decoded effect (.done _)

private theorem readByte_mask (m : Mem) (address : Val) :
    (m.readSize .b address &&& 255#64) = (m.read address).zeroExtend 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rcases Nat.lt_or_ge i 8 with low | high
  · have ones : (255#64).getLsbD i = true := by
      change (255 : Nat).testBit i = true
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [BitVec.getLsbD_and, ones]
  · simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, high, Nat.not_lt.mpr high]

private theorem fetched_lost (base : Val) (s : Cpu) (loaded : Loaded base s.mem) (live : s.ms = none)
    {offset next : Nat} {disp : Val} (entry : s.rip = address base offset)
    (testFit : offset < 2^64) (branchFit : offset + 8 < 2^64)
    (testDecode : decode (image.drop offset) =
      some ⟨.bin .test .b (.mem {base := some .r9, disp := 128}) (.imm (-1)), 8⟩)
    (branchDecode : decode (image.drop (offset + 8)) = some ⟨.jcc .ne disp, 2⟩)
    (nextPC : (offset + 8) + 2 = next)
    (targetPC : address base (offset + 8) + BitVec.ofNat 64 2 + disp = address base 266)
    (canonicalExit : canonical (address base 266) = true) :
    let lost := s.mem.read (s.regs.r9 + 128) != 0
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if lost then 266 else next) := by
  intro lost
  let q := step ⟨.bin .test .b (.mem {base := some .r9, disp := 128}) (.imm (-1)), 8⟩ s
  have byteZero (b : BitVec 8) : (b.zeroExtend 64 == 0) = (b == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.zeroExtend, BitVec.toNat_setWidth]
    change (b.toNat % 2^64 = 0) ↔ b.toNat = 0
    have bound := b.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  have factsQ : q.mem = s.mem ∧ q.ms = none ∧ q.regs = s.regs ∧ q.rip = address base (offset + 8) ∧
      q.flags.zf = !lost := by
    simp [q, lost, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get,
      Ea.addr, Ea.offset, entry, address_add, Flags.logic, Flags.fromResult, Value.isZero,
      Value.trunc, Size.mask, bne]
    simp only [BitVec.and_assoc]
    change (s.mem.readSize .b (s.regs.r9 + 128) &&& 255#64 == 0) = _
    rw [readByte_mask, byteZero]
    rfl
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ⟩ := factsQ
  let t := {q with rip := address base (if lost then 266 else next)}
  have op : step ⟨.jcc .ne disp, 2⟩ q = t :=
    branch_on base q liveQ lost pcQ nextPC targetPC canonicalExit (by simp [Cc.eval, zfQ])
  refine ⟨t, ?_, liveQ, memQ, regsQ, rfl⟩
  exact take live loaded testFit entry testDecode rfl <|
    take liveQ (memQ.symm ▸ loaded) branchFit pcQ branchDecode op <| .done _

theorem fetched_strict_lost (base : Val) (s : Cpu) (loaded : Loaded base s.mem) (live : s.ms = none)
    (entry : s.rip = address base 166) (canonicalExit : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.mem.read (s.regs.r9 + 128) != 0 then 266 else 176) :=
  fetched_lost base s loaded live (disp := 90) entry (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega) canonicalExit

theorem fetched_heuristic_lost (base : Val) (s : Cpu) (loaded : Loaded base s.mem) (live : s.ms = none)
    (entry : s.rip = address base 232) (canonicalExit : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = address base (if s.mem.read (s.regs.r9 + 128) != 0 then 266 else 242) :=
  fetched_lost base s loaded live (disp := 24) entry (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) rfl (by unfold address; bv_omega) canonicalExit

private theorem branchAt (base : Val) (s : Cpu) (loaded : Loaded base s.mem) (live : s.ms = none)
    {offset target next : Nat} {disp : Val} {condition : Cc} (entry : s.rip = address base offset)
    (fit : offset < 2^64)
    (decoded : decode (image.drop offset) = some ⟨.jcc condition disp, 2⟩)
    (nextPC : offset + 2 = next)
    (targetPC : address base offset + BitVec.ofNat 64 2 + disp = address base target)
    (canon : canonical (address base target) = true)
    (verdict : Bool) (decideBranch : condition.eval s.flags = verdict) :
    ExactSteps base 1 s {s with rip := address base (if verdict then target else next)} :=
  take live loaded fit entry decoded
    (branch_on base s live verdict entry nextPC targetPC canon decideBranch) (.done _)

theorem ExactSteps.append {base : Val} {n m : Nat} {s q t : Cpu}
    (first : ExactSteps base n s q) (rest : ExactSteps base m q t) : ExactSteps base (n + m) s t := by
  induction first with
  | done => simpa using rest
  | next live loaded pc fit decoded fetch _ ih =>
    simpa only [Nat.succ_add] using ExactSteps.next live loaded pc fit decoded fetch (ih rest)

private theorem fetched_compare_branch (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) {offset len target next : Nat} {disp branchDisp : Val} {dst src : GPR}
    {condition : Cc} (entry : s.rip = address base offset)
    (compareFit : offset < 2^64) (branchFit : offset + len < 2^64)
    (compareDecode : decode (image.drop offset) =
      some ⟨.bin .cmp .q (.reg dst) (.mem {base := some src, disp := disp}), len⟩)
    (branchDecode : decode (image.drop (offset + len)) = some ⟨.jcc condition branchDisp, 2⟩)
    (nextPC : offset + len + 2 = next)
    (targetPC : address base (offset + len) + BitVec.ofNat 64 2 + branchDisp = address base target)
    (canon : canonical (address base target) = true)
    (verdict : Bool) (decides : ∀ f : Flags, f.zf = (s.regs.get dst == readWord s src disp) →
      f.cf = decide (s.regs.get dst < readWord s src disp) → condition.eval f = verdict) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.flags.zf = (s.regs.get dst == readWord s src disp) ∧
      t.flags.cf = decide (s.regs.get dst < readWord s src disp) ∧
      t.rip = address base (if verdict then target else next) := by
  let q := step ⟨.bin .cmp .q (.reg dst) (.mem {base := some src, disp := disp}), len⟩ s
  obtain ⟨memQ, liveQ, regsQ, pcQ, zfQ, cfQ⟩ := compareMem s live dst src disp len
  have here : q.rip = address base (offset + len) := pcQ.trans (entry ▸ address_add base offset len)
  refine ⟨{q with rip := address base (if verdict then target else next)}, ?_, liveQ, memQ, regsQ, zfQ, cfQ, rfl⟩
  exact take live loaded compareFit entry compareDecode rfl <|
    branchAt base q (memQ.symm ▸ loaded) liveQ here branchFit branchDecode nextPC targetPC
      canon verdict (decides _ zfQ cfQ)

theorem fetched_strict_sent (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 176) :
    let t := {s with regs := s.regs.set .r11 (readWord s .r9 104), rip := address base 180}
    ExactSteps base 1 s t :=
  loadWordAt base s loaded live (width := 4) (dest := .r11) (src := .r9) (disp := 104) entry (by decide) (by decide +kernel)

theorem fetched_heuristic_sent (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 242) :
    let t := {s with regs := s.regs.set .r11 (readWord s .r9 104), rip := address base 246}
    ExactSteps base 1 s t :=
  loadWordAt base s loaded live (width := 4) (dest := .r11) (src := .r9) (disp := 104) entry (by decide) (by decide +kernel)

theorem fetched_connection_sent (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 194) :
    let t := {s with regs := s.regs.set .rax (readWord s .rsi 2120), rip := address base 201}
    ExactSteps base 1 s t :=
  loadWordAt base s loaded live (width := 7) (dest := .rax) (src := .rsi) (disp := 2120) entry (by decide) (by decide +kernel)

theorem fetched_strict_written (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 180)
    (canon : canonical (address base 212) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.flags.zf = (s.regs.r11 == readWord s .r9 96) ∧
      t.flags.cf = decide (s.regs.r11 < readWord s .r9 96) ∧
      t.rip = address base (if s.regs.r11 == readWord s .r9 96 then 212 else 186) :=
  fetched_compare_branch base s loaded live (condition := .e) (branchDisp := (26))
    (len := 4) (dst := .r11) (src := .r9) (disp := 96) entry (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl (by unfold address; bv_omega) canon (s.regs.r11 == readWord s .r9 96) (by intro f equality _; exact equality)

theorem fetched_heuristic_written (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 246)
    (canon : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.flags.zf = (s.regs.r11 == readWord s .r9 96) ∧
      t.flags.cf = decide (s.regs.r11 < readWord s .r9 96) ∧
      t.rip = address base (if decide (s.regs.r11 < readWord s .r9 96) then 266 else 252) :=
  fetched_compare_branch base s loaded live (condition := .b) (branchDisp := (14))
    (len := 4) (dst := .r11) (src := .r9) (disp := 96) entry (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl (by unfold address; bv_omega) canon (decide (s.regs.r11 < readWord s .r9 96)) (by intro f _ below; exact below)

theorem fetched_stream_limit (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 188)
    (canon : canonical (address base 86) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.flags.zf = (s.regs.r11 == readWord s .r9 120) ∧
      t.flags.cf = decide (s.regs.r11 < readWord s .r9 120) ∧
      t.rip = address base (if decide (readWord s .r9 120 ≤ s.regs.r11) then 86 else 194) :=
  fetched_compare_branch base s loaded live (condition := .ae) (branchDisp := (-108))
    (len := 4) (dst := .r11) (src := .r9) (disp := 120) entry (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl (by unfold address; bv_omega) canon (decide (readWord s .r9 120 ≤ s.regs.r11)) (by
      intro f _ below
      change (!f.cf) = _
      rw [below]
      simp [← decide_not, BitVec.not_lt, Regs.get])

theorem fetched_connection_limit (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 201)
    (canon : canonical (address base 266) = true) :
    ∃ t, ExactSteps base 2 s t ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.flags.zf = (s.regs.rax == readWord s .rsi 2112) ∧
      t.flags.cf = decide (s.regs.rax < readWord s .rsi 2112) ∧
      t.rip = address base (if decide (s.regs.rax < readWord s .rsi 2112) then 266 else 210) :=
  fetched_compare_branch base s loaded live (condition := .b) (branchDisp := (56))
    (len := 7) (dst := .rax) (src := .rsi) (disp := 2112) entry (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl (by unfold address; bv_omega) canon (decide (s.regs.rax < readWord s .rsi 2112)) (by intro f _ below; exact below)

theorem fetched_strict_past_written (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 186)
    (canon : canonical (address base 86) = true)
    (equality : s.flags.zf = false) :
    ExactSteps base 1 s {s with rip := address base (if !s.flags.cf then 86 else 188)} :=
  branchAt base s loaded live (condition := .a) (disp := (-102)) entry (by decide)
    (by decide +kernel) rfl (by unfold address; bv_omega) canon (!s.flags.cf)
    (by simp [Cc.eval, equality])

theorem fetched_connection_next (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 210)
    (canon : canonical (address base 86) = true) :
    ExactSteps base 1 s {s with rip := address base 86} :=
  jumpAt base s loaded live (disp := (-126)) entry (by decide) (by decide +kernel)
    (by unfold address; bv_omega) canon

theorem fetched_fin_selector (base : Val) (s : Cpu) (loaded : Loaded base s.mem)
    (live : s.ms = none) (entry : s.rip = address base 221)
    (canon : canonical (address base 252) = true) :
    ExactSteps base 1 s {s with rip := address base 252} :=
  jumpAt base s loaded live (disp := 29) entry (by decide) (by decide +kernel)
    (by unfold address; bv_omega) canon

private theorem low_sub_equal (a b : Val) (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    ((a - b) &&& 4294967295#64 == 0) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
  change ((((2^64 - b.toNat) + a.toNat) % 2^64) &&& (2^32 - 1)) = 0 ↔ a.toNat = b.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem fetched_fin_bits (base : Val) (s : Cpu)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 252)
    (canon : canonical (address base 86) = true) :
    let fin := s.regs.r10 &&& 0x30 == 0x10
    ∃ t, ExactSteps base 3 s t ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with r10 := s.regs.r10 &&& 0x30} ∧
      t.rip = address base (if fin then 266 else 86) := by
  intro fin
  let q := step ⟨.bin .and .d (.reg .r10) (.imm 0x30), 4⟩ s
  let u := step ⟨.bin .cmp .d (.reg .r10) (.imm 0x10), 4⟩ q
  have factsQ : q.mem = s.mem ∧ q.ms = none ∧ q.rip = address base 256 ∧
      q.regs = {s.regs with r10 := s.regs.r10 &&& 0x30} := by
    simp [q, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, entry, address_add]
    exact mask_d _ _ (by decide)
  obtain ⟨memQ, liveQ, pcQ, regsQ⟩ := factsQ
  have factsU : u.mem = s.mem ∧ u.ms = none ∧ u.rip = address base 260 ∧
      u.regs = {s.regs with r10 := s.regs.r10 &&& 0x30} ∧ u.flags.zf = fin := by
    simp [u, step, Cpu.stopped, liveQ, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, regsQ, memQ,
      pcQ, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, address_add, fin]
    rw [BitVec.and_assoc s.regs.r10 0x30#64 4294967295#64,
      show (0x30#64 &&& 4294967295#64) = 0x30#64 by decide,
      BitVec.and_assoc, show (4294967295#64 &&& 4294967295#64) = 4294967295#64 by decide]
    apply low_sub_equal
    · rw [BitVec.toNat_and]
      exact Nat.and_lt_two_pow _ (by decide : 48 < 2^32)
    · decide
  obtain ⟨memU, liveU, pcU, regsU, zfU⟩ := factsU
  let t := {u with rip := address base (if fin then 266 else 86)}
  have op : step ⟨.jcc .ne (-180), 6⟩ u = t := by
    have eq := branch_on base u liveU (!fin) pcU (show 260 + 6 = 266 from rfl)
      (disp := (-180)) (condition := .ne) (by unfold address; bv_omega) canon
      (by simp [Cc.eval, zfU])
    rw [eq]
    cases verdict : fin <;> simp [t, verdict]
  refine ⟨t, ?_, liveU, memU, regsU, rfl⟩
  exact take live loaded (by decide) entry (by decide +kernel) rfl <|
    take liveQ (memQ.symm ▸ loaded) (by decide) pcQ (by decide +kernel) rfl <|
      take liveU (memU.symm ▸ loaded) (by decide) pcU (by decide +kernel) op <| .done _

#print axioms fetched_fin_bits

#print axioms fetched_arguments
#print axioms fetched_mode
#print axioms fetched_connection_state
#print axioms fetched_application_flags
#print axioms fetched_control_flags
#print axioms fetched_retire_control
#print axioms fetched_stream_setup
#print axioms fetched_slot_sentinel
#print axioms fetched_slot_address
#print axioms fetched_slot_id
#print axioms fetched_slot_controls
#print axioms fetched_slot_mode

end Quic.AppPending.X86_64
