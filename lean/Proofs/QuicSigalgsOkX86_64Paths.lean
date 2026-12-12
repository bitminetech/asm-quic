import Proofs.QuicSigalgsOkX86_64Walk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 230

namespace Quic.SigalgsOk.X86_64
open X86
open Quic.Baseline (Address)

def guards (p : Public) : Bool :=
  decide (4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0)

def entryRows (p : Public) : List Row :=
  counted p :: [bare p 1, bare p 2, bare p 3] ++
    if p.extent < 4 then []
    else [bare p 4, bare p 5] ++ if 65535 < p.extent then [] else [bare p 6, bare p 7]

theorem entryIndices (p : Public) : Indices (entryRows p) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [Indices, entryRows, hs, hl, counted, bare, encodings]


theorem checkEntry (os : OS) (l : Quic.Put24.Contract.Load os.profile) (s : Cpu)
    (entry : Loaded os l s) :
    let p := key (os := os) l s
    let t := along p.entry s (entryRows p)
    plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧ t.regs.rdi = p.span ∧
      t.regs.rdx = p.output ∧ t.regs.r8 = extent s ∧ t.regs.rax = 0 ∧
      t.regs.rsp = p.stack ∧ t.rip = address p.entry (if guards p then 29 else 84) := by
  let p := key (os := os) l s
  let n := extent s
  have he : p.extent = n.toNat := rfl
  have hcount : s.mem.readSize .q s.regs.rsi = n := rfl
  have pc : s.rip = address p.entry 0 := by simpa [p, key, address] using entry.pc
  have hp : s.regs.rsi = p.countPointer := rfl
  rw [hp] at hcount
  have hout : s.regs.rdx = p.output := rfl
  have hspan : s.regs.rdi = p.span := rfl
  have hstack : s.regs.rsp = p.stack := rfl
  let t := along p.entry s (entryRows p)
  change plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧ t.regs.rdi = p.span ∧
      t.regs.rdx = p.output ∧ t.regs.r8 = n ∧ t.regs.rax = 0 ∧
      t.regs.rsp = p.stack ∧ t.rip = address p.entry (if guards p then 29 else 84)
  have par (u : Bool) (f : Flags) :
      Cc.ne.eval (Flags.logic .q (n &&& 1#64) u f) = decide (n.toNat % 2 ≠ 0) :=
    parityNE n u f
  by_cases hs : n.toNat < 4 <;> by_cases hl : 65535 < n.toNat <;> by_cases heven : n.toNat % 2 = 0
  all_goals
    have s' : 4 ≤ n.toNat ↔ ¬ n.toNat < 4 := by omega
    have l' : n.toNat ≤ 65535 ↔ ¬ 65535 < n.toNat := by omega
    simp [t, entryRows, along, plan, guards, counted, bare, event, scalar, observe,
      atPC, write, logical, cmp, branch, encodings, offsets, Ea.addr, Ea.offset, Regs.set,
      Regs.get, Scale.toVal, pc, hcount, hp, hout, hspan, hstack, he, hs, hl, heven, s', l',
      Cpu.undefBit, par]
  all_goals
    try simp only [parityNE n, heven, decide_true, decide_false, Bool.true_eq_false,
      Bool.false_eq_true, if_false, if_true]
  all_goals rfl


def validationRows (p : Public) : List Row :=
  [readRow p 8 0, readRow p 9 1, bare p 10, bare p 11, bare p 12, bare p 13, bare p 14]

theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, encodings]

theorem checkValidation (p : Public) (s : Cpu)
    (pc : s.rip = address p.entry 29) (input : s.regs.rdi = p.span)
    (out : s.regs.rdx = p.output) (sp : s.regs.rsp = p.stack)
    (zero : s.regs.rax = 0) (extentEq : s.regs.r8.toNat = p.extent)
    (small : 4 ≤ p.extent) :
    let hi := UInt8.ofBitVec (s.mem.read (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read (address p.span 1))
    let t := along p.entry s (validationRows p)
    plan p.entry (validationRows p) s t ∧ t.mem = s.mem ∧ t.regs.rdx = p.output ∧
      t.regs.rax = 0 ∧ t.regs.rsp = p.stack ∧
      if uint16 hi lo = p.extent - 2 then ScanStart p t 0 (p.extent-2)
      else t.rip = address p.entry 84 := by
  let w := s.regs.r8
  have hsub : w - 2 = BitVec.ofNat 64 (p.extent-2) := by
    have h' : w = BitVec.ofNat 64 ((p.extent - 2) + 2) := by
      rw [show p.extent - 2 + 2 = p.extent by omega, ← extentEq]
      exact (BitVec.ofNat_toNat 64 w).symm
    rw [h', BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (2#64)
  have hLen : p.extent - 2 < 2^64 := by have h := w.isLt; omega
  have hsubNat : (s.regs.r8 - 2#64).toNat = p.extent - 2 := by
    change (w - 2).toNat = _
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen]
  have addrZero (q : Address) : address q 0 = q := by simp [address]
  by_cases matched : uint16 (UInt8.ofBitVec (s.mem.read (address p.span 0)))
      (UInt8.ofBitVec (s.mem.read (address p.span 1))) = p.extent - 2
  all_goals
    rw [addrZero] at matched
    simp [plan, along, validationRows, readRow, readAt, bare, event, scalar, observe,
      encodings, offsets, Ea.addr, Ea.offset, Scale.toVal, atPC, write, Regs.get, Regs.set,
      cmp, branch, byteWord, shiftLength, subtract, logical, Cpu.undefBit, pc, input, out,
      sp, zero, hsubNat, addrZero, matched, -BitVec.toNat_setWidth, -BitVec.toNat_sub,
      -BitVec.toNat_or, -BitVec.toNat_shiftLeft]
  all_goals
    try rw [hsubNat]
    try simp [matched]
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals first | exact (addrZero _).symm | exact {
      pc := rfl
      input := (addrZero _).symm
      count := hsub
      output := rfl
      link := rfl
      noMatch := rfl }

end Quic.SigalgsOk.X86_64
