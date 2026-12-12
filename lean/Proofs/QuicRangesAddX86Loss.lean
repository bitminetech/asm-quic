import Proofs.QuicRangesAddX86Overlap

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)
attribute [local irreducible] reference plan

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
  obtain ⟨w, cursors, setup, wlen, wPc, wLive, wMem', wRegs⟩ :=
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
  obtain ⟨x, scanned, advance, xlen, xPc, xLive, xMem, xRegs⟩ :=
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
  obtain ⟨y, selected, select, ylen, yPc, yLive, yMem, yRegs⟩ :=
    scan_stop base cont x (xMem'.symm ▸ loaded) (xPc.trans wPc) xLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) stops
  have yMem' := yMem.trans xMem'
  have headRun := chain_join (chain_join setup advance) select
  have headBound : (cursors ++ scanned ++ selected).length ≤ 44 := by
    simp only [List.length_append]
    omega

  by_cases last : n = 4
  · rw [if_pos (atEnd.mpr last)] at yPc
    refine ⟨y, _, headRun, by omega, yPc, yLive, yMem', ?_⟩
    rw [yRegs, xRegs, wRegs']
  · rw [if_neg (fun equal => last (atEnd.mp equal))] at yPc
    obtain ⟨z, matched, classify, zlen, zPc, zLive, zMem, zRegs⟩ :=
      classify_candidate base cont y (yMem'.symm ▸ loaded) yPc yLive
        (bound _ (by decide +kernel)) (canon 138 (by decide +kernel))
    have disjoint : y.regs.rdx.toNat < (y.mem.readSize .q y.regs.rcx).toNat := by
      rw [yMem', yRegs, xRegs, wRegs']
      exact (gap (by omega)).2
    rw [if_pos disjoint] at zPc
    refine ⟨z, _, chain_join headRun classify, ?_, zPc, zLive, zMem.trans yMem', ?_⟩
    · simp only [List.length_append]
      omega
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
      (.next step183 (.next step185 (.nil _))))))), by change 7 ≤ 7; decide, rfl, live, rfl, ?_⟩
    rw [if_pos atEnd]
    rfl
  · have yes : Cc.eval .ne p183.flags = true := by simp [p183, Cc.eval, zf_sub, atEnd]
    have target : p183.rip + BitVec.ofNat 64 2 + 4 = address base 189 := by
      change address base 183 + BitVec.ofNat 64 2 + 4 = _
      rw [address_next base 183 2]
      exact address_next base 185 4
    rw [branch_taken p183 live .ne 4 2 _ yes target (canon 189 (by decide))] at step183
    refine ⟨_, _, .next step138 (.next step141 (.next step174 (.next step178 (.next step180
      (.next step183 (.nil _)))))), by change 6 ≤ 7; decide, rfl, live, rfl, ?_⟩
    rw [if_neg atEnd]

end Quic.RangesAdd.X86_64
