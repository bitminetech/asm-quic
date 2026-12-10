import Proofs.QuicTlsHashX86_64Execute

/-! Indexed stack saves adapted from asm-discv5 Discv5BucketX86_64Prologue. -/
namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile}

def spillRegister : Nat → GPR
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | _ => .r15

def spillAddress (s : Cpu) (n : Nat) : Val := s.regs.rsp - BitVec.ofNat 64 (8 * n)

def spills (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | n + 1 => (spills s n).writeSize .q (spillAddress s (n + 1)) (s.regs.get (spillRegister n))

def afterPush (link : LinkProfile) (s : Cpu) (n : Nat) : Cpu :=
  { s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 (instructions link)[n]!.1 }

theorem offset_nat (p : Val) (n : Nat) (fit : p.toNat + n < 2^64) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt fit]

theorem spill_nat {base : Val} {s : Cpu} (e : EntryConditions link base s) {n : Nat}
    (fit : n ≤ 12) : (spillAddress s n).toNat = s.regs.rsp.toNat - 8*n := by
  have enough := e.stackLower
  have small : (BitVec.ofNat 64 (8*n)).toNat = 8*n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold spillAddress
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8*n)).toNat ≤ s.regs.rsp.toNat; rw [small]; omega), small]

theorem spill_byte_nat {base : Val} {s : Cpu} (e : EntryConditions link base s) {n j : Nat}
    (fit : n ≤ 12) (byte : j < 8) :
    (spillAddress s n + BitVec.ofNat 64 j).toNat = s.regs.rsp.toNat - 8*n + j := by
  have upper := e.stackUpper
  rw [offset_nat, spill_nat e fit]
  rw [spill_nat e fit]
  omega

theorem write_spill_outside {base : Val} {s : Cpu} (e : EntryConditions link base s) (m : Mem) (v a : Val)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 12) (sep : outside a (s.regs.rsp.toNat - 96) 96) :
    (m.writeSize .q (spillAddress s n) v).read a = m.read a := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have h := congrArg BitVec.toNat eq
  have enough := e.stackLower
  rw [spill_byte_nat e fit hj] at h
  unfold outside at sep
  omega

theorem spills_outside {base : Val} {s : Cpu} (e : EntryConditions link base s) (n : Nat)
    (fit : n ≤ 6) {a : Val} (sep : outside a (s.regs.rsp.toNat - 96) 96) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills
    rw [write_spill_outside e _ _ _ (by omega) (by omega) sep]
    exact ih (by omega)

theorem afterPush_image {base : Val} {s : Cpu} (e : EntryConditions link base s) (n : Nat) (fit : n ≤ 6) :
    memoryBytes (afterPush link s n).mem base (image link).length = image link := by
  refine (bytes_agree _ _ _ _ ?_).trans e.imageLoaded
  intro i hi
  apply spills_outside e n fit
  have h := (e.codeSeparate i hi).1
  have enough := e.stackLower
  unfold outside at h ⊢
  omega

theorem spill_one_less (s : Cpu) (n : Nat) : spillAddress s n - 8#64 = spillAddress s (n + 1) := by
  have offset : 8 * (n + 1) = 8 * n + 8 := by omega
  change s.regs.rsp - BitVec.ofNat 64 (8 * n) - BitVec.ofNat 64 8 =
    s.regs.rsp - BitVec.ofNat 64 (8 * (n + 1))
  rw [offset, BitVec.ofNat_add, BitVec.sub_sub]

private theorem push_instruction (n : Nat) (fit : n < 6) :
    (instructions link)[n]!.2 = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    (instructions link)[n]!.1 + (if n < 2 then 1 else 2) = (instructions link)[n + 1]!.1 := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases link <;> decide

theorem push_step {base : Val} {s : Cpu} (e : EntryConditions link base s) (n : Nat) (fit : n < 6) :
    Replay link base (afterPush link s n) 1 (afterPush link s (n + 1)) := by
  let i : Fin 18 := ⟨n, by omega⟩
  have live : (afterPush link s n).ms = none := e.running
  obtain ⟨instruction, offset⟩ := push_instruction n fit
  have readReg : (afterPush link s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step (instructions link)[i.val]!.2 (afterPush link s n) = afterPush link s (n + 1) := by
    change step (instructions link)[n]!.2 _ = _
    rw [instruction, push_effect _ _ _ live, readReg]
    have nextPC : (afterPush link s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush link s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 (instructions link)[n]!.1 + BitVec.ofNat 64 (if n < 2 then 1 else 2) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
      rfl
    rw [nextPC]
    change { (afterPush link s n) with
      regs := { (afterPush link s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush link s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have pc : (afterPush link s n).rip = base + BitVec.ofNat 64 (instructions link)[i.val]!.1 := by
    change s.rip + _ = base + _
    rw [e.pc]
  simpa only [executed] using replay_at link base (afterPush link s n) i live (afterPush_image e n (by omega)) pc

theorem pushes {base : Val} {s : Cpu} (e : EntryConditions link base s) (n : Nat) (fit : n ≤ 6) :
    Replay link base s n (afterPush link s n) := by
  induction n with
  | zero =>
    have same : afterPush link s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).trans (push_step e n (by omega))

end Quic.TlsHash.X86_64
