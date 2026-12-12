import Proofs.QuicRangesAddX86Overlap

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)
attribute [local irreducible] reference plan

def lossPositionTrace (base : Val) (atEnd : Bool) : List Obs :=
  [siteObservation base 138 3, siteObservation base 141 2, siteObservation base 174 4,
    siteObservation base 178 2, siteObservation base 180 3, siteObservation base 183 2] ++
      if atEnd then [siteObservation base 185 4] else []

def lossWidenTrace (base edge : Val) : List Obs :=
  [siteObservation base 189 4 [⟨.read, edge-16, 8⟩], siteObservation base 193 3,
    siteObservation base 196 4, siteObservation base 200 4 [⟨.read, edge-8, 8⟩],
    siteObservation base 204 3, siteObservation base 207 4, siteObservation base 211 4,
    siteObservation base 215 3, siteObservation base 218 4, siteObservation base 222 2,
    siteObservation base 224 3]

def fullLossTrace (l : Layout) (index : Nat) : List Obs :=
  ((scannedTrace l.code l.list l.request 4 index 4 ++ lossPositionTrace l.code (decide (index=4))) ++
      lossWidenTrace l.code (l.list+72)) ++ compactFinalTrace l.code l.list l.stack (min index 3) 4 4

set_option maxHeartbeats 2000000 in
/-- Select the widening path for a full four-slot loss list. -/
theorem select_full_loss (base cont : Val) (s : Cpu) (n : Nat)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (capacity : s.mem.readSize .q (s.regs.rsi + 16) = 4)
    (count : entryCount s = 4)
    (order : (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat)
    (nFits : n ≤ 4)
    (earlier : ∀ i < n, let a := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
      (s.mem.readSize .q (a + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat)
    (gap : n < 4 → let a := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * n)
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (a + 8)).toNat ∧
      (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q a).toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 47 ∧
      trace = scannedTrace base s.regs.rdi s.regs.rsi 4 n 4 ∧
      t.rip = address base 138 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rax := 4
        r9 := 4
        rcx := s.regs.rdi + 8 + BitVec.ofNat 64 (16*n)
        r8 := s.regs.rdi + 72
        rsi := s.mem.readSize .q s.regs.rsi
        rdx := s.mem.readSize .q (s.regs.rsi+8)
        r10 := t.regs.r10} := by
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address base off) = true :=
    fun off member => canon off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have countFits : (entryCount s).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 16)).toNat := by
    rw [count, capacity]
    exact Nat.le_refl _
  obtain ⟨w, cursors, setup, wlen, wShape, wPc, wLive, wMem', wRegs⟩ :=
    enter_valid base cont s loaded pc live apart canon (Or.inl capacity) countFits order
  have wRegs' : w.regs = {s.regs with
      rax := 4
      r9 := 4
      rdx := s.mem.readSize .q (s.regs.rsi + 8)
      rsi := s.mem.readSize .q s.regs.rsi
      rcx := s.regs.rdi + 8
      r8 := s.regs.rdi + 72} := by
    rw [wRegs, capacity, count]
    change {s.regs with
      rax := 4
      r9 := 4
      rdx := s.mem.readSize .q (s.regs.rsi + 8)
      rsi := s.mem.readSize .q s.regs.rsi
      rcx := s.regs.rdi + 8
      r8 := s.regs.rdi + 8 + 64#64} = _
    rw [BitVec.add_assoc]
    rfl
  have pointer (i : Nat) (hi : i ≤ 4) :
      w.regs.rcx + BitVec.ofNat 64 (16 * i) = w.regs.r8 ↔ i = 4 := by
    rw [wRegs']
    change (s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i) = s.regs.rdi + 72) ↔ i = 4
    constructor
    · intro eq
      rw [BitVec.add_assoc] at eq
      have offsetEq : 8#64 + BitVec.ofNat 64 (16 * i) = 72#64 := by bv_omega
      have nh := congrArg BitVec.toNat offsetEq
      change (8#64 + BitVec.ofNat 64 (16 * i)).toNat = 72 at nh
      rw [show BitVec.ofNat 64 8 + BitVec.ofNat 64 (16 * i) =
          BitVec.ofNat 64 (8 + 16 * i) from (BitVec.ofNat_add _ _).symm,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 16 * i < 2^64)] at nh
      omega
    · rintro rfl
      rw [BitVec.add_assoc]
      rfl
  have active (i : Nat) (hi : i < n) :
      w.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ w.regs.r8 :=
    fun equal => by have := (pointer i (by omega)).mp equal; omega
  have earlier' (i : Nat) (hi : i < n) :
      (w.mem.readSize .q (w.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat <
        w.regs.rsi.toNat := by
    rw [wMem', wRegs']
    exact earlier i hi
  obtain ⟨x, scanned, advance, xlen, xShape, xPc, xLive, xMem, xRegs⟩ :=
    scan_prefix base cont w n (wMem'.symm ▸ loaded) wPc wLive (bound _ (by decide +kernel))
      (canon 62 (by decide +kernel)) active earlier'
  have xMem' := xMem.trans wMem'
  have atEnd : x.regs.rcx = x.regs.r8 ↔ n = 4 := by
    rw [xRegs]
    exact pointer n nFits
  have stops : x.regs.rcx = x.regs.r8 ∨
      x.regs.rsi.toNat ≤ (x.mem.readSize .q (x.regs.rcx + 8)).toNat := by
    by_cases last : n = 4
    · exact Or.inl (atEnd.mpr last)
    · right
      rw [xMem', xRegs, wRegs']
      exact (gap (by omega)).1
  obtain ⟨y, selected, select, ylen, yShape, yPc, yLive, yMem, yRegs⟩ :=
    scan_stop base cont x (xMem'.symm ▸ loaded) (xPc.trans wPc) xLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) stops
  have yMem' := yMem.trans xMem'
  have headRun := chain_join (chain_join setup advance) select
  have headBound : (cursors ++ scanned ++ selected).length ≤ 44 := by
    simp only [List.length_append]
    omega

  have eqEnd : decide (x.regs.rcx = x.regs.r8) = decide (n = 4) := by
    by_cases h : n = 4
    · simp [h, atEnd.mpr h]
    · have ne : x.regs.rcx ≠ x.regs.r8 := fun q => h (atEnd.mp q)
      simp [h, ne]
  have headShape : cursors ++ scanned ++ selected =
      validEntryTrace base s.regs.rdi s.regs.rsi 4 ++ scanPrefixTrace base n (s.regs.rdi+8) ++
        scanStopTrace base (s.regs.rdi+8+BitVec.ofNat 64 (16*n)) (decide (n=4)) := by
    rw [wShape, xShape, yShape, capacity, eqEnd, xRegs, wRegs']
  by_cases last : n = 4
  · rw [if_pos (atEnd.mpr last)] at yPc
    refine ⟨y, _, headRun, by omega, ?_, yPc, yLive, yMem', ?_⟩
    · rw [headShape]
      simp [scannedTrace, last]
    · rw [yRegs, xRegs, wRegs']
  · rw [if_neg (fun equal => last (atEnd.mp equal))] at yPc
    obtain ⟨z, matched, classify, zlen, zShape, zPc, zLive, zMem, zRegs⟩ :=
      classify_candidate base cont y (yMem'.symm ▸ loaded) yPc yLive
        (bound _ (by decide +kernel)) (canon 138 (by decide +kernel))
    have disjoint : y.regs.rdx.toNat < (y.mem.readSize .q y.regs.rcx).toNat := by
      rw [yMem', yRegs, xRegs, wRegs']
      exact (gap (by omega)).2
    rw [if_pos disjoint] at zPc
    refine ⟨z, _, chain_join headRun classify, ?_, ?_, zPc, zLive, zMem.trans yMem', ?_⟩
    · simp only [List.length_append]
      omega
    · rw [headShape, zShape, yRegs, xRegs, wRegs']
      simp [scannedTrace, last]
    · have eq := zRegs
      rw [yMem', yRegs, xRegs, wRegs'] at eq
      rw [eq]


/-- The full loss fallback selects the current slot or the last slot if the cursor reached the end. -/
theorem position_full_loss (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 138) (live : s.ms = none)
    (apart : ∀ off ∈ ([138, 141, 174, 178, 180, 183, 185] : List Nat), address base off ≠ cont)
    (canon : ∀ off ∈ ([174, 189] : List Nat), canonical (address base off) = true)
    (count : s.regs.rax = 4) (capacity : s.regs.r9 = 4) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 7 ∧
      trace = lossPositionTrace base (decide (s.regs.rcx = s.regs.r8)) ∧
      t.rip = address base 189 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rcx := if s.regs.rcx = s.regs.r8 then s.regs.rcx - 16 else s.regs.rcx} := by
  let p141 := {s with
    flags := Flags.sub .q s.regs.rax s.regs.r9 s.flags
    rip := address base 141}
  let p174 := {p141 with rip := address base 174}
  let p178 := {p174 with
    flags := Flags.sub .q s.regs.r9 4 p174.flags
    rip := address base 178}
  let p180 := {p178 with rip := address base 180}
  let p183 := {p180 with flags := Flags.sub .q s.regs.rcx s.regs.r8 p180.flags, rip := address base 183}
  let p185 := {p183 with rip := address base 185}
  have step138 := at_step loaded pc live (pc ▸ apart 138 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 138) =
      some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩)
  rw [cmp_regs s live .rax .r9 3, pc, address_next base 138 3] at step138
  change transition base cont s _ p141 at step138
  have step141 := at_step (off := 141) (s := p141) loaded rfl live (apart 141 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 141) = some ⟨.jcc .e 31, 2⟩)
  have full : Cc.eval .e p141.flags = true := by simp [p141, Cc.eval, zf_sub, count, capacity]
  have target174 : p141.rip + BitVec.ofNat 64 2 + 31 = address base 174 := by
    change address base 141 + BitVec.ofNat 64 2 + 31 = _
    rw [address_next base 141 2]
    exact address_next base 143 31
  rw [branch_taken p141 live .e 31 2 _ full target174 (canon 174 (by decide))] at step141
  change transition base cont p141 _ p174 at step141
  have step174 := at_step (off := 174) (s := p174) loaded rfl live (apart 174 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 174) = some (⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩ : Instr))
  have eq174 : step (⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩ : Instr) p174 = p178 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes,
      Regs.get, p174, p141, p178, address, live, BitVec.add_assoc]
  rw [eq174] at step174
  have step178 := at_step (off := 178) (s := p178) loaded rfl live (apart 178 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 178) = some ⟨.jcc .ne 112, 2⟩)
  have isLoss : Cc.eval .ne p178.flags = false := by
    simp [p178, Cc.eval, zf_sub, capacity]
  rw [branch_skipped p178 live .ne 112 2 _ isLoss (address_next base 178 2)] at step178
  change transition base cont p178 _ p180 at step178
  have step180 := at_step (off := 180) (s := p180) loaded rfl live (apart 180 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 180) = some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩)
  rw [cmp_regs p180 live .rcx .r8 3, show p180.rip = address base 180 from rfl, address_next base 180 3] at step180
  change transition base cont p180 _ p183 at step180
  have step183 := at_step (off := 183) (s := p183) loaded rfl live (apart 183 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 183) = some ⟨.jcc .ne 4, 2⟩)
  by_cases atEnd : s.regs.rcx = s.regs.r8
  · have no : Cc.eval .ne p183.flags = false := by simp [p183, Cc.eval, zf_sub, atEnd]
    rw [branch_skipped p183 live .ne 4 2 _ no (address_next base 183 2)] at step183
    change transition base cont p183 _ p185 at step183
    have step185 := at_step (off := 185) (s := p185) loaded rfl live (apart 185 (by decide))
      (by decide +kernel) (by decide +kernel : decode (image.drop 185) = some ⟨.bin .sub .q (.reg .rcx) (.imm 16), 4⟩)
    rw [sub_imm p185 live .rcx 16 4, show p185.rip = address base 185 from rfl, address_next base 185 4] at step185
    refine ⟨_, _, .next step138 (.next step141 (.next step174 (.next step178 (.next step180
      (.next step183 (.next step185 (.nil _))))))), by change 7 ≤ 7; decide, ?_, rfl, live, rfl, ?_⟩
    · simp [lossPositionTrace, atEnd, siteObservation, observe, pc, operandAddress, p141, p174, p178, p180, p183, p185]
    · rw [if_pos atEnd]
      rfl
  · have yes : Cc.eval .ne p183.flags = true := by simp [p183, Cc.eval, zf_sub, atEnd]
    have target : p183.rip + BitVec.ofNat 64 2 + 4 = address base 189 := by
      change address base 183 + BitVec.ofNat 64 2 + 4 = _
      rw [address_next base 183 2]
      exact address_next base 185 4
    rw [branch_taken p183 live .ne 4 2 _ yes target (canon 189 (by decide))] at step183
    refine ⟨_, _, .next step138 (.next step141 (.next step174 (.next step178 (.next step180
      (.next step183 (.nil _)))))), by change 6 ≤ 7; decide, ?_, rfl, live, rfl, ?_⟩
    · simp [lossPositionTrace, atEnd, siteObservation, observe, pc, operandAddress, p141, p174, p178, p180, p183]
    · rw [if_neg atEnd]


private theorem maskQ (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

set_option maxRecDepth 4000 in
/-- Widen against the original last slot and calculate the new count before compaction. -/
theorem widen_full_loss (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 189) (live : s.ms = none)
    (apart : ∀ off ∈ ([189,193,196,200,204,207,211,215,218,222,224] : List Nat), address base off ≠ cont) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 11 ∧ trace = lossWidenTrace base s.regs.r8 ∧
      t.rip = address base 227 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rsi := lower (s.mem.readSize .q (s.regs.r8-16)) s.regs.rsi
        rdx := upper (s.mem.readSize .q (s.regs.r8-8)) s.regs.rdx
        rax := (((s.regs.rcx-8-s.regs.rdi) >>> (4 : Nat)).setWidth 32 + 1).setWidth 64
        r9 := s.regs.r8
        r10 := s.mem.readSize .q (s.regs.r8-16)
        r11 := s.mem.readSize .q (s.regs.r8-8)} := by
  let p193 := {s with regs := {s.regs with r10 := s.mem.readSize .q (s.regs.r8 - 16)}, rip := address base 193}
  let p196 := {p193 with flags := Flags.sub .q p193.regs.r10 p193.regs.rsi p193.flags, rip := address base 196}
  let p200 := {p196 with regs := {p196.regs with rsi := lower p196.regs.r10 s.regs.rsi}, rip := address base 200}
  let p204 := {p200 with regs := {p200.regs with r11 := s.mem.readSize .q (s.regs.r8 - 8)}, rip := address base 204}
  let p207 := {p204 with flags := Flags.sub .q p204.regs.r11 p204.regs.rdx p204.flags, rip := address base 207}
  let p211 := {p207 with regs := {p207.regs with rdx := upper p207.regs.r11 s.regs.rdx}, rip := address base 211}
  let p215 := {p211 with regs := {p211.regs with rax := s.regs.rcx - 8}, rip := address base 215}
  let p218 := {p215 with regs := {p215.regs with rax := p215.regs.rax - s.regs.rdi}, flags := Flags.sub .q p215.regs.rax s.regs.rdi p215.flags, rip := address base 218}
  let p222 :=
    let (cf, u) := p218.undefBit
    let (ofl, v) := u.undefBit
    let (af, w) := v.undefBit
    {w with
      regs := {p218.regs with rax := p218.regs.rax >>> (4 : Nat)}
      flags := Flags.shiftFlags .shr .q p218.regs.rax (p218.regs.rax >>> (4 : Nat)) 4 cf ofl af w.flags
      rip := address base 222}
  let p224 := {p222 with regs := {p222.regs with rax := ((p222.regs.rax.setWidth 32) + 1).setWidth 64}, flags := (step ⟨.un .inc .d (.reg .rax), 2⟩ p222).flags, rip := address base 224}
  let p227 := {p224 with regs := {p224.regs with r9 := s.regs.r8}, rip := address base 227}

  have eq196 : step ⟨.cmov .b .q .rsi (.reg .r10), 4⟩ p196 = p200 := by
    have test : Cc.eval .b p196.flags = decide (p196.regs.r10.toNat < s.regs.rsi.toNat) := carry_sub _ _ _
    rw [cmov_reg p196 live .b .rsi .r10 4, test, show p196.rip = address base 196 from rfl,
      address_next base 196 4]
    by_cases h : p196.regs.r10.toNat < s.regs.rsi.toNat
    · simp [h, p200, lower, Regs.get, Regs.set]
    · simp [h, p200, lower]
      rfl
  have eq207 : step ⟨.cmov .a .q .rdx (.reg .r11), 4⟩ p207 = p211 := by
    have test : Cc.eval .a p207.flags = decide (s.regs.rdx.toNat < p207.regs.r11.toNat) := above_sub _ _ _
    rw [cmov_reg p207 live .a .rdx .r11 4, test, show p207.rip = address base 207 from rfl,
      address_next base 207 4]
    by_cases h : s.regs.rdx.toNat < p207.regs.r11.toNat
    · simp [h, p211, upper, Regs.get, Regs.set]
    · simp [h, p211, upper]
      rfl
  have live215 : p215.ms = none := live
  have pc215 : p215.rip = address base 215 := rfl
  have eq215 : step ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩ p215 = p218 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, live215, pc215, address_next,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, maskQ, p218, Flags.subResult, show p215.regs.rdi = s.regs.rdi from rfl]
  have live218 : p218.ms = none := live
  have pc218 : p218.rip = address base 218 := rfl
  have eq218 : step ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩ p218 = p222 := by
    simp [step, Cpu.stopped, Op.lockIllegal, live218, pc218, address_next, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
      Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get, Regs.set, Value.trunc,
      Size.mask, maskQ, Flags.shiftCount, p222, Cpu.undefBit]
  have live222 : p222.ms = none := by simpa [p222, Cpu.undefBit] using live
  have pc222 : p222.rip = address base 222 := rfl
  have eq222 : step ⟨.un .inc .d (.reg .rax), 2⟩ p222 = p224 := by
    simp [step, Cpu.stopped, Op.lockIllegal, live222, pc222, address_next, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
      Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get, Regs.set, Value.trunc,
      Size.mask, p224, Flags.addResult, Value.trunc]
    have inc (w : Val) : ((w &&& 4294967295#64) + 1#64) &&& 4294967295#64 &&& 4294967295#64 =
        BitVec.setWidth 64 (BitVec.setWidth 32 w + 1#32) := by
      apply BitVec.eq_of_toNat_eq
      have mask (n : Nat) : n &&& 4294967295 = n % 4294967296 :=
        Nat.and_two_pow_sub_one_eq_mod n 32
      simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.reduceToNat, mask]
      omega
    exact inc _
  have live224 : p224.ms = none := live222
  have mem222 : p222.mem = s.mem := by simp [p222, Cpu.undefBit, p218, p215, p211, p207, p204, p200, p196, p193]
  have pc224 : p224.rip = address base 224 := rfl
  have eq224 : step ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ p224 = p227 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, live224, pc224, address_next,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
      Value.trunc, Value.writeView, Size.mask, maskQ, Regs.get, Regs.set, p227, show p224.regs.r8 = s.regs.r8 from rfl]
  have step189 := at_step (off := 189) (s := s) loaded pc live (pc ▸ apart 189 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 189) = some ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := -16}), 4⟩)
  rw [load_q s live .r10 .r8 (-16) 4, pc, address_next base 189 4, ← BitVec.sub_eq_add_neg] at step189
  change transition base cont s _ p193 at step189
  have step193 := at_step (off := 193) (s := p193) loaded rfl live (apart 193 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 193) = some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩)
  rw [cmp_regs p193 live .r10 .rsi 3, show p193.rip = address base 193 from rfl, address_next base 193 3] at step193
  change transition base cont p193 _ p196 at step193
  have step196 := at_step (off := 196) (s := p196) loaded rfl live (apart 196 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 196) = some ⟨.cmov .b .q .rsi (.reg .r10), 4⟩)
  rw [eq196] at step196
  change transition base cont p196 _ p200 at step196
  have step200 := at_step (off := 200) (s := p200) loaded rfl live (apart 200 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 200) = some ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := -8}), 4⟩)
  rw [load_q p200 live .r11 .r8 (-8) 4, show p200.rip = address base 200 from rfl, address_next base 200 4, ← BitVec.sub_eq_add_neg] at step200
  change transition base cont p200 _ p204 at step200
  have step204 := at_step (off := 204) (s := p204) loaded rfl live (apart 204 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 204) = some ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩)
  rw [cmp_regs p204 live .r11 .rdx 3, show p204.rip = address base 204 from rfl, address_next base 204 3] at step204
  change transition base cont p204 _ p207 at step204
  have step207 := at_step (off := 207) (s := p207) loaded rfl live (apart 207 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 207) = some ⟨.cmov .a .q .rdx (.reg .r11), 4⟩)
  rw [eq207] at step207
  change transition base cont p207 _ p211 at step207
  have step211 := at_step (off := 211) (s := p211) loaded rfl live (apart 211 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 211) = some ⟨.lea .q .rax {base := some .rcx, disp := -8}, 4⟩)
  rw [lea_offset p211 live .rax .rcx (-8) 4, show p211.rip = address base 211 from rfl, address_next base 211 4, ← BitVec.sub_eq_add_neg] at step211
  change transition base cont p211 _ p215 at step211
  have step215 := at_step (off := 215) (s := p215) loaded rfl live (apart 215 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 215) = some ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩)
  rw [eq215] at step215
  change transition base cont p215 _ p218 at step215
  have step218 := at_step (off := 218) (s := p218) loaded rfl live (apart 218 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 218) = some ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩)
  rw [eq218] at step218
  change transition base cont p218 _ p222 at step218
  have step222 := at_step (off := 222) (s := p222) (mem222.symm ▸ loaded) rfl live222 (apart 222 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 222) = some ⟨.un .inc .d (.reg .rax), 2⟩)
  rw [eq222] at step222
  change transition base cont p222 _ p224 at step222
  have step224 := at_step (off := 224) (s := p224) (mem222.symm ▸ loaded) rfl live224 (apart 224 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 224) = some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩)
  rw [eq224] at step224
  change transition base cont p224 _ p227 at step224
  refine ⟨p227, _, .next step189 (.next step193 (.next step196 (.next step200 (.next step204 (.next step207 (.next step211 (.next step215 (.next step218 (.next step222 (.next step224 (.nil _))))))))))), rfl, ?_, rfl, live224, mem222, rfl⟩
  simp [lossWidenTrace, siteObservation, observe, pc, operandAddress, Ea.addr, Ea.offset, Regs.get,
    p193, p196, p200, p204, p207, p211, p215, p218, p222, p224, BitVec.sub_eq_add_neg, Size.bytes]

set_option maxHeartbeats 3500000 in
/-- Check the whole full-loss branch against the independently specified widened splice. -/
theorem registered_full_loss (os : OS) (load : Load os.profile) (s : Cpu) (index : Nat)
    (entered : Entered (registered os) load s)
    (full : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat = 4)
    (capacity : (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity = 4)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (indexFits : index ≤ 4)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) s.regs.rdi.toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) s.regs.rdi.toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop < r.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 256 ∧ trace = fullLossTrace (layout load s) index ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let list := active m l.list.toNat
  have requestFits : s.regs.rsi.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m s.regs.rsi.toNat =
      ⟨⟨s.mem.readSize .q s.regs.rsi, s.mem.readSize .q (s.regs.rsi + 8)⟩,
        (s.mem.readSize .q (s.regs.rsi + 16)).toNat⟩ := by
    simpa [m] using requestAt_machine s.mem s.regs.rsi.toNat requestFits
  have cap : s.mem.readSize .q (s.regs.rsi + 16) = 4 := by
    change (requestAt m s.regs.rsi.toNat).capacity = 4 at capacity
    rw [req] at capacity
    exact BitVec.eq_of_toNat_eq capacity
  have countNat : (s.mem.read s.regs.rdi).toNat = 4 := by
    have eq := count_machine s.mem s.regs.rdi.toNat s.regs.rdi.isLt
    rw [full] at eq
    simpa using eq.symm
  have count : entryCount s = 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [entryCount, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact countNat
  have size : (listLoan m l).size = 72 := by
    have capEq : (requestAt m l.request.toNat).capacity = 4 := capacity
    simp [listLoan, listBytes, capEq, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + (listLoan m l).size ≤ 2^64 := loans.list
    rw [size] at valid
    simpa [show RangesRemove.count m l.list.toNat = 4 from full, RangesRemove.listSize] using valid
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  have addr (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  let row (i : Nat) : Interval := ⟨s.mem.readSize .q (ptr i), s.mem.readSize .q (ptr i + 8)⟩
  have listEq : list = (List.range 4).map row := by
    unfold list
    rw [active_machine _ _ listFits]
    have n : (s.mem.read (BitVec.ofNat 64 l.list.toNat)).toNat = 4 := by
      simpa [l, layout] using countNat
    rw [n]
    apply List.map_congr_left
    intro i _
    unfold row
    rw [addr]
  have pick (i : Nat) (hi : i < 4) : list[i]? = some (row i) := by
    rw [listEq]
    simp [hi]
  have beforeIndex (i : Nat) (hi : i < index) :
      (s.mem.readSize .q (ptr i + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat := by
    have member : row i ∈ list.take index := by
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take]
      simp [hi, pick i (by omega)]
    have h := earlier (row i) member
    change (row i).stop < (requestAt m s.regs.rsi.toNat).incoming.start at h
    rw [req] at h
    exact h
  have disjointGap (hi : index < 4) :
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (ptr index + 8)).toNat ∧
        (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q (ptr index)).toNat := by
    have hd : (list.drop index).head? = some (row index) := by
      rw [List.head?_eq_getElem?, List.getElem?_drop]
      simpa using pick index hi
    have h := gap (row index) hd
    change ¬ (row index).stop < (requestAt m s.regs.rsi.toNat).incoming.start ∧
      (requestAt m s.regs.rsi.toNat).incoming.stop < (row index).start at h
    rw [req] at h
    exact ⟨Nat.le_of_not_gt h.1, h.2⟩
  have noReverse :
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat := by
    change ¬ (requestAt m s.regs.rsi.toNat).incoming.stop < (requestAt m s.regs.rsi.toNat).incoming.start at ordered
    rw [req] at ordered
    exact Nat.le_of_not_gt ordered

  obtain ⟨u, selected, select, headLen, headShape, uPc, uLive, uMem, uRegs⟩ :=
    select_full_loss l.code l.continuation s index admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical cap count noReverse indexFits beforeIndex disjointGap
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load s loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address load.actualEntry off) = true :=
    fun off member => admitted.codeCanonical off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨v, positioned, position, posLen, posShape, vPc, vLive, vMem, vRegs⟩ :=
    position_full_loss l.code l.continuation u (uMem.symm ▸ admitted.image) uPc uLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) (by rw [uRegs]) (by rw [uRegs])
  have vBytes := vMem.trans uMem
  obtain ⟨w, widened, widen, wideLen, wideShape, wPc, wLive, wMem, wRegs⟩ :=
    widen_full_loss l.code l.continuation v (vBytes.symm ▸ admitted.image) vPc vLive (bound _ (by decide +kernel))
  have wBytes := wMem.trans vBytes
  let first := min index 3
  have firstFits : first < 4 := by dsimp [first]; omega
  have edge : u.regs.r8 = ptr 4 := by rw [uRegs]; simp [ptr, BitVec.add_assoc]
  have cursor : u.regs.rcx = ptr index := by rw [uRegs]
  have ptrEq (eq : ptr index = ptr 4) : index = 4 := by
    dsimp [ptr] at eq
    have n : BitVec.ofNat 64 (16*index) = BitVec.ofNat 64 (16*4) := by bv_omega
    have h := congrArg BitVec.toNat n
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by decide)] at h
    omega
  have vFirst : v.regs.rcx = ptr first := by
    rw [vRegs]
    change (if u.regs.rcx = u.regs.r8 then u.regs.rcx - 16 else u.regs.rcx) = _
    rw [edge, cursor]
    by_cases last : index = 4
    · subst index
      dsimp [first, ptr]
      rw [if_pos rfl]
      change s.regs.rdi + 8 + 64 - 16 = s.regs.rdi + 8 + 48
      bv_omega
    · rw [if_neg (fun h => last (ptrEq h)), show first = index by dsimp [first]; omega]
  have vEdge : v.regs.r8 = s.regs.rdi + 72 := by rw [vRegs, uRegs]
  have vStack : v.regs.rsp = s.regs.rsp := by rw [vRegs, uRegs]
  have vList : v.regs.rdi = s.regs.rdi := by rw [vRegs, uRegs]
  have vStart : v.regs.rsi = s.mem.readSize .q s.regs.rsi := by rw [vRegs, uRegs]
  have vStop : v.regs.rdx = s.mem.readSize .q (s.regs.rsi + 8) := by rw [vRegs, uRegs]
  have wFirst : w.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat first) := by
    rw [wRegs]
    exact vFirst.trans (addr first)
  have wEdge : w.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat 4) := by
    rw [wRegs, vRegs]
    exact edge.trans (addr 4)
  have wCursor : w.regs.r9 = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat 4) := by
    rw [wRegs, vRegs]
    exact edge.trans (addr 4)
  have wStack : w.regs.rsp = s.regs.rsp := by rw [wRegs]; exact vStack
  have wList : w.regs.rdi = s.regs.rdi := by rw [wRegs]; exact vList
  have wReturn : w.mem.readSize .q w.regs.rsp = l.continuation := by
    rw [wBytes, wStack]
    exact admitted.continuation
  have wCount : w.regs.rax = BitVec.ofNat 64 (first+1) := by
    rw [wRegs]
    change (((v.regs.rcx-8-v.regs.rdi) >>> (4 : Nat)).setWidth 32 + 1).setWidth 64 = _
    rw [vFirst, vList]
    have difference : ptr first - 8 - s.regs.rdi = BitVec.ofNat 64 (16*first) := by
      dsimp [ptr]
      bv_omega
    rw [difference]
    have low : BitVec.ofNat 64 (16*first) >>> (4 : Nat) = BitVec.ofNat 64 first := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      change (16*first) >>> 4 = first
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [low]
    bv_omega
  let final := row 3
  let incoming := (requestAt m l.request.toNat).incoming
  let splice : Splice := ⟨first, 4, hull incoming final⟩
  have ptrLast : ptr 3 = s.regs.rdi + 72 - 16 := by dsimp [ptr]; bv_omega
  have ptrLastStop : ptr 3 + 8 = s.regs.rdi + 72 - 8 := by rw [ptrLast]; bv_omega
  have wStart : w.regs.rsi = splice.interval.start := by
    rw [wRegs]
    change lower (v.mem.readSize .q (v.regs.r8-16)) v.regs.rsi = _
    rw [vBytes, vEdge, vStart, ← ptrLast]
    have input : incoming.start = s.mem.readSize .q s.regs.rsi := by
      simp [incoming, l, layout, req]
    rw [← input]
    simpa only [final, row, splice] using lower_hull incoming final
  have wStop : w.regs.rdx = splice.interval.stop := by
    rw [wRegs]
    change upper (v.mem.readSize .q (v.regs.r8-8)) v.regs.rdx = _
    rw [vBytes, vEdge, vStop, ← ptrLastStop]
    have input : incoming.stop = s.mem.readSize .q (s.regs.rsi+8) := by
      simp [incoming, l, layout, req]
    rw [← input]
    simpa only [final, row, splice] using upper_hull incoming final
  obtain ⟨t, finish, finishRun, finishLen, finishShape, tPc, tLive, tSp, tStatus, tRegs, tBytes⟩ :=
    compact_finalize os load s w first 4 4 loans (wBytes.symm ▸ admitted.image) wPc wLive
      admitted.codeCanonical admitted.continuationCanonical wReturn wStack wList (by decide)
      ⟨firstFits, by decide⟩ wFirst wCursor wEdge (by rw [size]; decide)
  have listCount : list.length = 4 := (active_length _ _).trans full
  have lastRow : list.getLast? = some final := by
    have notEmpty : list ≠ [] := by intro h; simp [h] at listCount
    rw [List.getLast?_eq_some_getLast notEmpty, List.getLast_eq_getElem]
    have chosen := pick 3 (by decide)
    rw [List.getElem?_eq_getElem (by rw [listCount]; decide)] at chosen
    have idx : list.length - 1 = 3 := by omega
    simpa only [idx] using chosen
  have firstLen : (list.take index).length = index := by rw [List.length_take, listCount, Nat.min_eq_left indexFits]
  have ref : result (registered os) load s = (0, splice.byteAfter m l.list.toNat 4) := by
    have referenceEq := reference_full_loss_gap m l.list.toNat l.request.toNat full capacity ordered
      (list.take index) (list.drop index) (List.take_append_drop index list).symm earlier gap final lastRow
    rw [firstLen] at referenceEq
    exact referenceEq
  refine ⟨t, _, chain_join (chain_join (chain_join select position) widen) finishRun, ?_, ?_, tPc,
    ⟨tPc, by rwa [wStack] at tSp, tLive, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · have isEnd : decide (u.regs.rcx = u.regs.r8) = decide (index=4) := by
      rw [cursor, edge]
      by_cases h : index = 4
      · simp [h]
      · have ne : ptr index ≠ ptr 4 := fun eq => h (ptrEq eq)
        simp [h, ne]
    rw [headShape, posShape, wideShape, isEnd, vEdge, finishShape]
    rfl
  · intro r hold
    rw [tRegs r hold, wRegs, vRegs, uRegs]
    rcases hold with h | h | h | h | h | h <;> subst r <;> rfl
  · rw [ref]
    exact tStatus
  · rw [ref]
    change memoryBytes t.mem = splice.byteAfter m s.regs.rdi.toNat 4
    rw [tBytes, wBytes, wStart, wStop, wCount, byteAfter_compact _ _ _ _ ⟨firstFits, by change 4 ≤ 4; decide⟩]
    have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (first+1)).setWidth 8) = UInt8.ofNat (first+1) := by
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp
    rw [byte, show 4 + splice.first + 1 - splice.past = first+1 by dsimp [splice]; omega]
    rfl

end Quic.RangesAdd.X86_64
