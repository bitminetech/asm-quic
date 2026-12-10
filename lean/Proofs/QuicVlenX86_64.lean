import Std.Tactic.BVDecide

import Requirements.QuicVlenX86_64
import Proofs.QuicVlenReference

namespace Quic.Vlen.X86_64
open X86

theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
    after.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi} ∧
    after.rip = s.rip + 3 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s
    after.mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
    after.rip = s.rip + 3 ∧ after.regs = s.regs ∧ after.ms = none := by
  have mask (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by bv_decide
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, mask]

theorem cmp_effect (s : Cpu) (live : s.ms = none) (v : Val) (length : Nat) :
    let after := step ⟨.bin .cmp .q (.reg .rdx) (.imm v), length⟩ s
    after.regs = s.regs ∧ after.rip = s.rip + BitVec.ofNat 64 length ∧
    after.mem = s.mem ∧ after.ms = none ∧ after.flags.cf = s.regs.rdx.ult v := by
  have mask (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by bv_decide
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Size.mask, mask, Flags.sub, Flags.subCF, Flags.fromResult,
    Value.uval, BitVec.ult]

theorem mov_effect (s : Cpu) (live : s.ms = none) (v : Val) (length : Nat) :
    let after := step ⟨.mov .d (.reg .rax) (.imm v), length⟩ s
    after.regs = {s.regs with rax := v &&& 0xffffffff#64} ∧
    after.rip = s.rip + BitVec.ofNat 64 length ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

theorem branch_effect (s : Cpu) (live : s.ms = none) (delta target : Val)
    (destination : s.rip + BitVec.ofNat 64 2 + delta = target) (valid : canonical target = true) :
    let after := step ⟨.jcc .b delta, 2⟩ s
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none ∧
    after.flags = s.flags ∧ after.rip = (if s.flags.cf then target else s.rip + 2) := by
  rw [step_jcc .b delta live (fun _ => destination.symm ▸ valid), destination]
  simp [Cc.eval, live]

theorem status_effect (s : Cpu) (live : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = {s.regs with rax := 0} ∧ after.rip = s.rip + 2 ∧
    after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = {s.regs with rsp := s.regs.rsp + 8} ∧ after.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

theorem program_fetch (base : Val) (i : Nat) (bound : i < 14) :
    (program base).at? (base + BitVec.ofNat 64 offsets[i]!) = some instructions[i]! := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp [program, offsets, instructions, Program.at?]

/-- Retired instruction indices for the four possible reference widths. -/
def path (s : Cpu) : List Nat :=
  let v := (s.mem.readSize .q s.regs.rdi).toNat
  if v < 64 then [0,1,2,3,11,12,13]
  else if v < 16384 then [0,1,2,3,4,5,6,11,12,13]
  else if v < 1073741824 then [0,1,2,3,4,5,6,7,8,9,11,12,13]
  else [0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def pathState (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step instructions[(path s)[n]!]! (pathState s n)

theorem path_length (s : Cpu) : (path s).length = fuel s := by
  simp only [path, fuel]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- If each selected instruction is reached, the driver executes exactly that
    path. Establishing these premises from Entry is a separate obligation. -/
theorem replay_prefix (base : Val) (s : Cpu) (n : Nat)
    (ready : ∀ i, i < n → (pathState s i).stopped = false ∧
      (program base).at? (pathState s i).rip = some instructions[(path s)[i]!]!) :
    runP (program base) n s = pathState s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i h => ready i (Nat.lt_succ_of_lt h))
    have next := ready n (Nat.lt_succ_self n)
    rw [runP_add, prev]
    simp [runP, stepP, next.1, next.2, pathState]

theorem first_path (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (h : (s.mem.readSize .q s.regs.rdi).toNat < 64) :
    let t := pathState s 4
    t.rip = base + 47 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 1} := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, entry]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest can
  simp [pathState, path, h, instructions]
  simp_all [a, b, c, instructions, BitVec.ult]

theorem short_body (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (h : (s.mem.readSize .q s.regs.rdi).toNat < 64) :
    let t := pathState s 6
    t.rip = base + 52 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q s.regs.rsi 1 ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 0} := by
  let a := pathState s 4
  let b := step instructions[11]! a
  have ha := first_path base s live entry can h
  have hb := store_effect a (by simpa [a] using ha.2.1)
  have hc := status_effect b (by simpa [b, instructions] using hb.2.2.2)
  have hp : pathState s 6 = step instructions[12]! b := by
    simp only [pathState, path, if_pos h, List.getElem!_cons_zero, List.getElem!_cons_succ]
    simp [a, b, pathState, path, h]
  rw [hp]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ b).rip = _ ∧ _
  rw [hc.2.1, hc.2.2.2, hc.2.2.1, hc.1]
  simp only [b] at hb ⊢
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at hb ⊢
  simp_all [a, BitVec.add_assoc]

theorem second_path (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 64 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    (hi : (s.mem.readSize .q s.regs.rdi).toNat < 16384) :
    let t := pathState s 7
    t.rip = base + 47 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 2} := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, entry]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, entry]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  simp [pathState, path, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega, hi, instructions]
  simp_all [a, b, c, d, e, f, instructions, BitVec.ult]

theorem third_path (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 16384 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    (hi : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824) :
    let t := pathState s 10
    t.rip = base + 47 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 4} := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  let g := step instructions[6]! f
  let k := step instructions[7]! g
  let l := step instructions[8]! k
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, entry]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, entry]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  have hk := mov_effect g (by simpa [g, instructions] using hg.2.2.1) 4 5
  have hl := cmp_effect k (by simpa [k, instructions] using hk.2.2.2) 1073741824 7
  have dest3 : l.rip + BitVec.ofNat 64 2 + 5 = base + 47 := by
    simp [l, k, g, f, e, d, c, b, a, instructions] at hl hk hg hf he hd hc hb ha ⊢
    rw [hl.2.1, hk.2.1, hg.2.2.2.2, hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, entry]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega]
    bv_decide
  have hm := branch_effect l (by simpa [l, instructions] using hl.2.2.2.1) 5 (base + 47) dest3 can
  simp [pathState, path, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega, hi, instructions]
  simp_all [a, b, c, d, e, f, g, k, l, instructions, BitVec.ult]

theorem fourth_path (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 1073741824 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    :
    let t := pathState s 11
    t.rip = base + 47 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 8} := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  let g := step instructions[6]! f
  let k := step instructions[7]! g
  let l := step instructions[8]! k
  let m := step instructions[9]! l
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, entry]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, entry]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  have hk := mov_effect g (by simpa [g, instructions] using hg.2.2.1) 4 5
  have hl := cmp_effect k (by simpa [k, instructions] using hk.2.2.2) 1073741824 7
  have dest3 : l.rip + BitVec.ofNat 64 2 + 5 = base + 47 := by
    simp [l, k, g, f, e, d, c, b, a, instructions] at hl hk hg hf he hd hc hb ha ⊢
    rw [hl.2.1, hk.2.1, hg.2.2.2.2, hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, entry]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega]
    bv_decide
  have hm := branch_effect l (by simpa [l, instructions] using hl.2.2.2.1) 5 (base + 47) dest3 can
  have hn := mov_effect m (by simpa [m, instructions] using hm.2.2.1) 8 5
  simp [pathState, path, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 by omega, instructions]
  simp_all [a, b, c, d, e, f, g, k, l, m, instructions, BitVec.ult, BitVec.add_assoc,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega,
    show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 by omega]

theorem common_prefix (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62) :
    let t := pathState s (fuel s - 3)
    let v := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    t.rip = base + 47 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := BitVec.ofNat 64 (width v (by simpa [v] using bound))} := by
  by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
  · have p := first_path base s live entry can h1
    simpa [fuel, h1, width_cases] using p
  · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
    · have p := second_path base s live entry can (by omega) h2
      simpa [fuel, h1, h2, width_cases] using p
    · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824
      · have p := third_path base s live entry can (by omega) h3
        simpa [fuel, h1, h2, h3, width_cases] using p
      · have p := fourth_path base s live entry can (by omega)
        simpa [fuel, h1, h2, h3, width_cases] using p

theorem body_effect (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62) :
    let t := pathState s (fuel s - 1)
    let v := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    t.rip = base + 52 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (width v (by simpa [v] using bound))) ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 0} := by
  let a := pathState s (fuel s - 3)
  let b := step instructions[11]! a
  have ha := common_prefix base s live entry can bound
  have hb := store_effect a (by simpa [a] using ha.2.1)
  have hc := status_effect b (by simpa [b, instructions] using hb.2.2.2)
  have hp : pathState s (fuel s - 1) = step instructions[12]! b := by
    by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
    · simp [fuel, pathState, path, h1, a, b]
    · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
      · simp [fuel, pathState, path, h1, h2, a, b]
      · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824
        · simp [fuel, pathState, path, h1, h2, h3, a, b]
        · simp [fuel, pathState, path, h1, h2, h3, a, b]
  rw [hp]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ b).rip = _ ∧ _
  rw [hc.2.1, hc.2.2.2, hc.2.2.1, hc.1]
  simp only [b] at hb ⊢
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at hb ⊢
  simp_all [a, BitVec.add_assoc]

theorem writeN_frame (m : Mem) (p v a : Val) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.writeN]
    rw [ih]
    · apply Mem.read_write_ne
      simpa using outside 0 (by omega)
    · intro i hi
      have h := outside (i + 1) (by omega)
      have eq : p + BitVec.ofNat 64 (i + 1) = p + 1 + BitVec.ofNat 64 i := by
        simp only [BitVec.ofNat_add]; bv_decide
      rwa [eq] at h

theorem writeSize_frame (m : Mem) (p v a : Val)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.writeSize .q p v).read a = m.read a := by
  exact writeN_frame m p v a 8 outside

theorem body_preserves_return (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base)
    (can : canonical (base + 47) = true)
    (bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    (pathState s (fuel s - 1)).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have body := body_effect base s live entry can bound
  rw [body.2.2.1]
  apply Mem.readN_congr
  intro i hi
  apply writeSize_frame
  intro j hj
  exact disjoint i j hi hj

theorem contains_offset (r : Quic.Baseline.Region) (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have small : i < 2 ^ 64 := by unfold Quic.Baseline.Region.Valid at valid; omega
  have nowrap : r.base.toNat + i < 2 ^ 64 := by unfold Quic.Baseline.Region.Valid at valid; omega
  simp only [Quic.Baseline.Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt nowrap]
  omega

theorem return_output_disjoint (base : Val) (s : Cpu) (h : Entry base s) :
    ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j := by
  intro i j hi hj eq
  have rv : (returnRegion s).Valid := h.2.2.2.2.1
  have ov : (outputRegion s).Valid := h.2.2.2.1
  have disjoint : (returnRegion s).Disjoint (outputRegion s) := h.2.2.2.2.2.2.2.2.1
  have inret := contains_offset (returnRegion s) rv i hi
  have inout := contains_offset (outputRegion s) ov j hj
  have bad := disjoint _ inret
  apply bad
  simpa [returnRegion, outputRegion, eq] using inout

theorem path_effect (base : Val) (s : Cpu) (entry : Entry base s) :
    let t := pathState s (fuel s)
    let v := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bound : v.toNat < 2 ^ 62 := by simpa [v] using entry.2.2.2.2.2.2.2.2.2.2.2.2.1
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (width v bound)) ∧
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rax := 0, rsp := s.regs.rsp + 8} := by
  have live : s.ms = none := entry.2.1
  have start : s.rip = base := entry.1
  have can : canonical (base + 47) = true := entry.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62 := entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have target : canonical (s.mem.readSize .q s.regs.rsp) = true := entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let b := pathState s (fuel s - 1)
  have body := body_effect base s live start can bound
  have preserved := body_preserves_return base s live start can bound (return_output_disjoint base s entry)
  have canret : canonical (b.mem.readSize .q b.regs.rsp) = true := by
    simpa [b, body.2.2.2, preserved] using target
  have ret := return_effect b (by simpa [b] using body.2.1) canret
  have hp : pathState s (fuel s) = step instructions[13]! b := by
    by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
    · simp [fuel, pathState, path, h1, b]
    · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
      · simp [fuel, pathState, path, h1, h2, b]
      · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824
        · simp [fuel, pathState, path, h1, h2, h3, b]
        · simp [fuel, pathState, path, h1, h2, h3, b]
  rw [hp]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp_all [b]

theorem short_pc (base : Val) (s : Cpu) (live : s.ms = none) (start : s.rip = base)
    (can : canonical (base + 47) = true)
    (h : (s.mem.readSize .q s.regs.rdi).toNat < 64)
    (i : Nat) (hi : i < 7) :
    (pathState s i).rip = base + BitVec.ofNat 64 offsets[(path s)[i]!]! ∧
    (pathState s i).ms = none := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := pathState s 4
  let e := step instructions[11]! d
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have hd := first_path base s live start can h
  have he := store_effect d (by simpa [d] using hd.2.1)
  have hf := short_body base s live start can h
  simp [d, pathState, path, h, instructions] at he
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with q | q | q | q | q | q | q <;> subst i <;>
    simp [pathState, path, h, offsets, instructions] at * <;>
    simp_all [a, b, instructions, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
theorem second_pc (base : Val) (s : Cpu) (live : s.ms = none) (start : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 64 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    (hi : (s.mem.readSize .q s.regs.rdi).toNat < 16384)
    (i : Nat) (index : i < 10) :
    (pathState s i).rip = base + BitVec.ofNat 64 offsets[(path s)[i]!]! ∧
    (pathState s i).ms = none := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, start]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, start]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  have h1 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 := by omega
  let q := pathState s 7
  have hq := second_path base s live start can lo hi
  have hr := store_effect q (by simpa [q] using hq.2.1)
  have hs := body_effect base s live start can (by omega)
  simp [fuel, h1, hi] at hs
  simp [q, pathState, path, h1, hi, instructions] at hr
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases cases with z | z | z | z | z | z | z | z | z | z <;> subst i <;>
    simp [pathState, path, h1, hi, offsets, instructions] at * <;>
    simp_all [a, b, c, d, e, f, instructions, BitVec.ult, BitVec.add_assoc, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]

set_option maxHeartbeats 4000000 in
theorem third_pc (base : Val) (s : Cpu) (live : s.ms = none) (start : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 16384 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    (hi : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824)
    (i : Nat) (index : i < 13) :
    (pathState s i).rip = base + BitVec.ofNat 64 offsets[(path s)[i]!]! ∧
    (pathState s i).ms = none := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  let g := step instructions[6]! f
  let k := step instructions[7]! g
  let l := step instructions[8]! k
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, start]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, start]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  have hk := mov_effect g (by simpa [g, instructions] using hg.2.2.1) 4 5
  have hl := cmp_effect k (by simpa [k, instructions] using hk.2.2.2) 1073741824 7
  have dest3 : l.rip + BitVec.ofNat 64 2 + 5 = base + 47 := by
    simp [l, k, g, f, e, d, c, b, a, instructions] at hl hk hg hf he hd hc hb ha ⊢
    rw [hl.2.1, hk.2.1, hg.2.2.2.2, hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, start]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega]
    bv_decide
  have hm := branch_effect l (by simpa [l, instructions] using hl.2.2.2.1) 5 (base + 47) dest3 can
  have h1 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 := by omega
  have h2 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 := by omega
  let q := pathState s 10
  have hq := third_path base s live start can lo hi
  have hr := store_effect q (by simpa [q] using hq.2.1)
  have hs := body_effect base s live start can (by omega)
  simp [fuel, h1, h2, hi] at hs
  simp [q, pathState, path, h1, h2, hi, instructions] at hr
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with z | z | z | z | z | z | z | z | z | z | z | z | z <;> subst i <;>
    simp [pathState, path, h1, h2, hi, offsets, instructions] at * <;>
    simp_all [a, b, c, d, e, f, g, k, l, instructions, BitVec.ult, BitVec.add_assoc,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1024 in
theorem fourth_pc (base : Val) (s : Cpu) (live : s.ms = none) (start : s.rip = base)
    (can : canonical (base + 47) = true)
    (lo : 1073741824 ≤ (s.mem.readSize .q s.regs.rdi).toNat)
    (bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62)
    (i : Nat) (index : i < 14) :
    (pathState s i).rip = base + BitVec.ofNat 64 offsets[(path s)[i]!]! ∧
    (pathState s i).ms = none := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  let e := step instructions[4]! d
  let f := step instructions[5]! e
  let g := step instructions[6]! f
  let k := step instructions[7]! g
  let l := step instructions[8]! k
  let m := step instructions[9]! l
  have ha := load_effect s live
  have hb := mov_effect a (by simpa [a, instructions] using ha.2.2.2) 1 5
  have hc := cmp_effect b (by simpa [b, instructions] using hb.2.2.2) 64 4
  have dest1 : c.rip + BitVec.ofNat 64 2 + 33 = base + 47 := by
    simp [c, b, a, instructions] at hc hb ha ⊢
    rw [hc.2.1, hb.2.1, ha.2.1, start]
    bv_decide
  have hd := branch_effect c (by simpa [c, instructions] using hc.2.2.2.1) 33 (base + 47) dest1 can
  have he := mov_effect d (by simpa [d, instructions] using hd.2.2.1) 2 5
  have hf := cmp_effect e (by simpa [e, instructions] using he.2.2.2) 16384 7
  have dest2 : f.rip + BitVec.ofNat 64 2 + 19 = base + 47 := by
    simp [f, e, d, c, b, a, instructions] at hf he hd hc hb ha ⊢
    rw [hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, start]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega]
    bv_decide
  have hg := branch_effect f (by simpa [f, instructions] using hf.2.2.2.1) 19 (base + 47) dest2 can
  have hk := mov_effect g (by simpa [g, instructions] using hg.2.2.1) 4 5
  have hl := cmp_effect k (by simpa [k, instructions] using hk.2.2.2) 1073741824 7
  have dest3 : l.rip + BitVec.ofNat 64 2 + 5 = base + 47 := by
    simp [l, k, g, f, e, d, c, b, a, instructions] at hl hk hg hf he hd hc hb ha ⊢
    rw [hl.2.1, hk.2.1, hg.2.2.2.2, hf.2.1, he.2.1, hd.2.2.2.2, hc.2.1, hb.2.1, ha.2.1, start]
    simp_all [BitVec.ult, show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega]
    bv_decide
  have hm := branch_effect l (by simpa [l, instructions] using hl.2.2.2.1) 5 (base + 47) dest3 can
  have hn := mov_effect m (by simpa [m, instructions] using hm.2.2.1) 8 5
  have h3 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 := by omega
  have h1 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 := by omega
  have h2 : ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 := by omega
  by_cases last : i = 13
  · subst i
    have body := body_effect base s live start can bound
    simpa [fuel, path, offsets, h1, h2, h3] using And.intro body.1 body.2.1
  by_cases stored : i = 12
  · subst i
    have before := fourth_path base s live start can lo
    have store := store_effect (pathState s 11) before.2.1
    have instr : instructions[(path s)[11]!]! =
        ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ := by
      simp [path, h1, h2, h3, instructions]
    change (step instructions[(path s)[11]!]! (pathState s 11)).rip = _ ∧
      (step instructions[(path s)[11]!]! (pathState s 11)).ms = none
    rw [instr]
    simpa [before.1, path, h1, h2, h3, offsets, BitVec.add_assoc] using
      And.intro store.2.1 store.2.2.2
  by_cases writing : i = 11
  · subst i
    have before := fourth_path base s live start can lo
    simpa [path, h1, h2, h3, offsets] using And.intro before.1 before.2.1
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases cases with z | z | z | z | z | z | z | z | z | z | z <;> subst i <;>
    simp [pathState, path, h1, h2, h3, offsets, instructions] at * <;>
    simp_all [a, b, c, d, e, f, g, k, l, m, instructions, BitVec.ult, BitVec.add_assoc,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 64 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 16384 by omega,
      show ¬ (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 by omega]

theorem path_pc (base : Val) (s : Cpu) (entry : Entry base s) (i : Nat) (index : i < fuel s) :
    (pathState s i).rip = base + BitVec.ofNat 64 offsets[(path s)[i]!]! ∧
    (pathState s i).ms = none := by
  have live : s.ms = none := entry.2.1
  have can : canonical (base + 47) = true := entry.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bound : (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62 := entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
  · exact short_pc base s live entry.1 can h1 i (by simpa [fuel, h1] using index)
  · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
    · exact second_pc base s live entry.1 can (by omega) h2 i (by simpa [fuel, h1, h2] using index)
    · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824
      · exact third_pc base s live entry.1 can (by omega) h3 i (by simpa [fuel, h1, h2, h3] using index)
      · exact fourth_pc base s live entry.1 can (by omega) bound i (by simpa [fuel, h1, h2, h3] using index)

theorem path_index_bound (s : Cpu) (i : Nat) (index : i < fuel s) : (path s)[i]! < 14 := by
  have valid : i < (path s).length := by rwa [path_length]
  have bounded : ∀ j ∈ path s, j < 14 := by
    intro j member
    by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
    · simp [path, h1] at member
      omega
    · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
      · simp [path, h1, h2] at member
        omega
      · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 <;>
          simp [path, h1, h2, h3] at member <;> omega
  rw [getElem!_pos (path s) i valid]
  exact bounded _ (List.getElem_mem valid)

theorem run_to_path (base : Val) (s : Cpu) (entry : Entry base s) (n : Nat) (bound : n ≤ fuel s) :
    runP (program base) n s = pathState s n := by
  apply replay_prefix
  intro i lt
  have index : i < fuel s := by omega
  have state := path_pc base s entry i index
  constructor
  · simp [Cpu.stopped, state.2]
  · rw [state.1]
    exact program_fetch base _ (path_index_bound s i index)

theorem reference : ReferenceGuarantee := by
  intro base s entry
  unfold final
  rw [run_to_path base s entry (fuel s) (Nat.le_refl _)]
  exact (path_effect base s entry).2.2.1

theorem frame : FrameGuarantee := by
  intro base s entry a outside
  rw [reference base s entry]
  exact writeSize_frame _ _ _ _ outside

theorem call : CallGuarantee := by
  intro base s entry
  unfold final
  rw [run_to_path base s entry (fuel s) (Nat.le_refl _)]
  have effect := path_effect base s entry
  exact ⟨effect.2.2.2, effect.1, effect.2.1⟩

theorem pcs_length (p : Program) (n : Nat) (s : Cpu) : (pcs p n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [pcs, ih]

theorem pcs_at (p : Program) (n : Nat) (s : Cpu) (i : Nat) (index : i < n) :
    (pcs p n s)[i]'(by rwa [pcs_length]) = (runP p i s).rip := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have eq := ih (stepP p s) i (by omega)
      have run : runP p (i + 1) s = runP p i (stepP p s) := by
        rw [show i + 1 = 1 + i by omega, runP_add]
        rfl
      rw [run]
      exact eq

theorem path_of_fuel (s : Cpu) : path s =
    (if fuel s = 7 then [0,1,2,3,11,12,13]
     else if fuel s = 10 then [0,1,2,3,4,5,6,11,12,13]
     else if fuel s = 13 then [0,1,2,3,4,5,6,7,8,9,11,12,13]
     else [0,1,2,3,4,5,6,7,8,9,10,11,12,13]) := by
  by_cases h1 : (s.mem.readSize .q s.regs.rdi).toNat < 64
  · simp [path, fuel, h1]
  · by_cases h2 : (s.mem.readSize .q s.regs.rdi).toNat < 16384
    · simp [path, fuel, h1, h2]
    · by_cases h3 : (s.mem.readSize .q s.regs.rdi).toNat < 1073741824 <;>
        simp [path, fuel, h1, h2, h3]

theorem path_eq_of_fuel_eq (s t : Cpu) (same : fuel s = fuel t) : path s = path t := by
  rw [path_of_fuel s, path_of_fuel t, same]

theorem fetched_pc (base : Val) (s : Cpu) (entry : Entry base s) (i : Nat) (bound : i < fuel s) :
    (pcs (program base) (fuel s) s)[i]'(by rwa [pcs_length]) =
      base + BitVec.ofNat 64 offsets[(path s)[i]!]! :=
  (pcs_at _ _ _ _ bound).trans <|
    (congrArg Cpu.rip (run_to_path base s entry i (Nat.le_of_lt bound))).trans
      (path_pc base s entry i bound).1

set_option maxHeartbeats 2000000 in
theorem public_trace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ entry₁ entry₂ equiv
  rcases equiv with ⟨bases, inputs, outputs, stacks, fuels⟩
  subst b₂
  change (pcs (program b₁) (fuel s₁) s₁, _) = (pcs (program b₁) (fuel s₂) s₂, _)
  apply Prod.ext
  · apply List.ext_getElem
    · simpa only [pcs_length] using fuels
    · intro i h₁ h₂
      have i₁ : i < fuel s₁ := by simpa only [pcs_length] using h₁
      have i₂ : i < fuel s₂ := by simpa only [pcs_length] using h₂
      exact (fetched_pc b₁ s₁ entry₁ i i₁).trans
        ((congrArg (fun p : List Nat => b₁ + BitVec.ofNat 64 offsets[p[i]!]!)
          (path_eq_of_fuel_eq s₁ s₂ fuels)).trans (fetched_pc b₁ s₂ entry₂ i i₂).symm)
  · simp only [inputs, outputs, stacks]

theorem equal : EqualExpected := by
  constructor <;> first | exact reference | exact frame | exact call | exact public_trace

#print axioms equal

#print axioms fourth_pc
#print axioms third_pc
#print axioms second_pc
#print axioms short_pc
#print axioms path_effect
#print axioms body_effect
#print axioms common_prefix
#print axioms third_path
#print axioms fourth_path
#print axioms second_path
#print axioms short_body
#print axioms first_path
#print axioms path_length
#print axioms replay_prefix

#print axioms program_fetch

#print axioms branch_effect
#print axioms status_effect
#print axioms return_effect

#print axioms cmp_effect
#print axioms mov_effect

#print axioms load_effect
#print axioms store_effect
end Quic.Vlen.X86_64
