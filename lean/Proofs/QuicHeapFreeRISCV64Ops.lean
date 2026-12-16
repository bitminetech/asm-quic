import Proofs.QuicHeapFreeRISCV64Step

noncomputable section
set_option linter.unusedSimpArgs false
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

inductive Condition where
  | eq
  | ne
  | ge

def Condition.op : Condition → bop
  | .eq => .BEQ
  | .ne => .BNE
  | .ge => .BGEU

def Condition.holds : Condition → Address → Address → Bool
  | .eq => fun x y => decide (x = y)
  | .ne => fun x y => decide (x ≠ y)
  | .ge => fun x y => decide (y.toNat ≤ x.toNat)

theorem branch_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx) (cond : Condition)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 cond.op).run s = .ok (.Retire_Success ())
      (if cond.holds lhs rhs then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zKzJ_u lhs rhs = decide (rhs.toNat ≤ lhs.toNat) := by
    simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = _
    simp
  cases cond
  case eq =>
    by_cases h : lhs = rhs <;>
      simp [Condition.op, Condition.holds, execute_BTYPE, run_bind, left, right,
        beq_iff_eq, h, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]
  case ne =>
    by_cases h : lhs = rhs <;>
      simp [Condition.op, Condition.holds, execute_BTYPE, run_bind, left, right,
        bne, h, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]
  case ge =>
    by_cases h : rhs.toNat ≤ lhs.toNat <;>
      simp [Condition.op, Condition.holds, execute_BTYPE, run_bind, left, right,
        cmd, h, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]

theorem one_branch {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (cond : Condition) (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : expand (instructionAt off) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), cond.op))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if cond.holds x y then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if cond.holds x y then target else off + instructionWidth off
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s t ∧ At (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := branch_effect st _ _ _ _ imm _ _ cond pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : cond.holds x y
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site (by unfold executeLeaf; rw [encoding]; exact effect)

theorem pc_relative (base : Address) {off dest : Nat} (imm : Address)
    (eq : BitVec.ofNat 64 off + imm = BitVec.ofNat 64 dest) :
    address base off + imm = address base dest := by
  rw [address, BitVec.add_assoc, eq, address]

theorem add_word (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a+b) := (BitVec.ofNat_add a b).symm

theorem word_nat {v : Address} {n : Nat} (eq : v.toNat = n) : v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← eq, Nat.mod_eq_of_lt v.isLt]

theorem subtract_word {a b : Nat} (lower : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel lower)
  rw [BitVec.ofNat_add] at eq
  bv_omega

theorem xor_word (a b : Nat) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor]

theorem reg_has {s : RAMMachine} {n : Nat} {v : Address} (nonzero : n ≠ 0) :
    HasWord s n v ↔ s.regs.get? (xreg n) = some (word n v) := by
  simp only [HasWord, if_neg nonzero]

theorem reg_step_mem (base : Address) (off : Nat) (s : RAMMachine) (n : Nat) (v : Address) :
    (regStep base off s n v).mem = s.mem := rfl

theorem jump_step_mem (base : Address) (off : Nat) (s : RAMMachine) (to : Address) :
    (jumpStep base off s to).mem = s.mem := rfl

theorem skip_step_mem (base : Address) (off : Nat) (s : RAMMachine) :
    (skipStep base off s).mem = s.mem := rfl

theorem load_span {a : Invocation} {s : RAMMachine} {p : Buffers} {d w : Nat}
    (l : Leases p imageBytes.length 0) (fit : d+w ≤ p.extent) (pos : 0 < w) :
    (mappedBytes (mapping a s) (ptr p d) w).toNat = Quic.HeapAlloc.readLE (stateBytes (bytes a s) p) d w :=
  state_word l fit pos


theorem one_xor {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : expand (instructionAt off) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .XOR)) :
    let t := regStep load.actualEntry off s dst (x ^^^ y)
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind, run_pure, execute_RTYPE,
    stage_reads _ _ lhs _ leftKnown left, stage_reads _ _ rhs _ rightKnown right]
  erw [xregWrite _ dst writes]
  rfl

theorem one_sll {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : expand (instructionAt off) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SLL)) :
    let t := regStep load.actualEntry off s dst (x <<< (Sail.BitVec.extractLsb y 5 0).toNat)
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind, run_pure, execute_RTYPE,
    stage_reads _ _ lhs _ leftKnown left, stage_reads _ _ rhs _ rightKnown right]
  erw [xregWrite _ dst writes]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : expand (instructionAt off) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind, run_pure, execute_ITYPE, stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl

theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : expand (instructionAt off) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind, run_pure, execute_SHIFTIOP, stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  have extract : Sail.BitVec.extractLsb imm ((Int.ofNat Functions.log2_xlen)-1).toNat 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  erw [extract]
  rfl

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : expand (instructionAt off) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Tracked load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind, run_pure, execute_SHIFTIOP, stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  have extract : Sail.BitVec.extractLsb imm ((Int.ofNat Functions.log2_xlen)-1).toNat 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  erw [extract]
  rfl

def plain (p : Buffers) (off : Nat) : Event :=
  ⟨address p.entry off, fetchWidth (address p.entry off) off, []⟩

def readEvent (p : Buffers) (off : Nat) (v : Address) (w : Nat) : Event :=
  ⟨address p.entry off, fetchWidth (address p.entry off) off, [(.read, v, w)]⟩

def writeEvent (p : Buffers) (off : Nat) (v : Address) (w : Nat) : Event :=
  ⟨address p.entry off, fetchWidth (address p.entry off) off, [(.write, v, w)]⟩

theorem reg_value {s : RAMMachine} {n : Nat} {v : Address} (h : HasWord s n v) (ne : n ≠ 0) :
    (s.regs.get? (xreg n)).getD (word n 0) = word n v := by
  rw [word_seen h ne]
  rfl

theorem entry_at {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a) :
    At (a := a) load a.initial 0 := by
  exact ⟨by simpa [address] using entry.pc, resident_refl _ _⟩

end Quic.HeapFree.RISCV64
