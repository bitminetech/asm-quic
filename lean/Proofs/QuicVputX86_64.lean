import Requirements.QuicVputX86_64
import Proofs.QuicVputReference

namespace Quic.Vput.X86_64
open X86

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def instructions : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 64), 4⟩,
   ⟨.jcc .b 58, 2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 16384), 6⟩,
   ⟨.jcc .b 40, 2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 4), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 1073741824), 6⟩,
   ⟨.jcc .b 20, 2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩,
   ⟨.mov .q (.reg .r8) (.imm (-4611686018427387904)), 10⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jmp (.rel 12), 2⟩,
   ⟨.bin .or .d (.reg .rax) (.imm 2147483648), 5⟩,
   ⟨.jmp (.rel 5), 2⟩,
   ⟨.bin .or .d (.reg .rax) (.imm 16384), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩,
   ⟨.jcc .a 23, 2⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩,
   ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax), 4⟩,
   ⟨.shift .shr .q (.reg .rax) (.imm8 8), 4⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .ne (-17), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩]

theorem decode_image : sites.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

theorem sites_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = sites ++ [bytes.length] := by
  decide +kernel

private theorem runAt (base : Val) (s : Cpu) (i : Fin sites.length) (n : Nat)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 sites[i]) :
    run base (n + 1) s =
      (run base n (step instructions[i.val]! s)).map
        (fun (t, trace) => (t, observe s instructions[i.val]! ++ trace)) := by
  have decoded : decode (bytes.drop sites[i]) = some instructions[i.val]! := by
    have eq := congrArg (fun a : List (Option Instr) => a[i.val]!) decode_image
    have valid : i.val < instructions.length := i.isLt
    simpa [List.getElem!_eq_getElem?_getD, i.isLt, valid] using eq
  have small : sites[i] < 2^64 := by
    have all : ∀ offset ∈ sites, offset < 2^64 := by decide +kernel
    exact all _ (List.getElem_mem i.isLt)
  have delta : (s.rip - base).toNat = sites[i] := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    exact Nat.mod_eq_of_lt small
  have fetched : fetch base s = some instructions[i.val]! := by
    unfold fetch
    rw [image, delta]
    exact decoded
  simp only [run, live, Option.isSome_none, Bool.false_eq_true, if_false, fetched]
  change (run base n (step instructions[i.val]! s)).bind _ = _
  cases run base n (step instructions[i.val]! s) <;> rfl

private theorem low64 (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

private theorem loadInput (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ s =
      {s with regs := {s.regs with rax := value s}, rip := s.rip + 3} := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, value]

private theorem movD (s : Cpu) (live : s.ms = none) (dst : GPR) (v : Val) (length : Nat) :
    step ⟨.mov .d (.reg dst) (.imm v), length⟩ s =
      {s with regs := s.regs.set dst (v &&& 0xffffffff#64), rip := s.rip + BitVec.ofNat 64 length} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

private theorem cmpReg (s : Cpu) (live : s.ms = none) (dst : GPR) (v : Val) (length : Nat) :
    step ⟨.bin .cmp .q (.reg dst) (.imm v), length⟩ s =
      {s with flags := Flags.sub .q (s.regs.get dst) v s.flags, rip := s.rip + BitVec.ofNat 64 length} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, low64]

private theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Val) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

private theorem taken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (yes : c.eval s.flags = true) (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, yes, valid]

private theorem notTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (no : c.eval s.flags = false) :
    step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, no]

private theorem jump (s : Cpu) (live : s.ms = none) (d : Val)
    (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jmp (.rel d), 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, valid]

private theorem moveTag (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.imm (-4611686018427387904)), 10⟩ s =
      {s with regs := {s.regs with r8 := 0xc000000000000000}, rip := s.rip + 10} := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask, low64]

private def orState (s : Cpu) (sz : Size) (v : Val) (len : Nat) : Cpu :=
  let mask := sz.mask
  let data := (s.regs.rax ||| v) &&& mask
  let (af, q) := s.undefBit
  { q with
    regs := {s.regs with rax := data}
    flags := Flags.logic sz data af s.flags
    rip := s.rip + BitVec.ofNat 64 len }

private theorem orTag64 (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩ s = orState s .q s.regs.r8 3 := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, orState,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, low64]

private theorem orTag32 (s : Cpu) (live : s.ms = none) (v : Val) :
    step ⟨.bin .or .d (.reg .rax) (.imm v), 5⟩ s = orState s .d v 5 := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, orState,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, ← BitVec.and_or_distrib_right, BitVec.and_assoc]

private theorem masked32 (v : Val) (h : v.toNat < 2^32) : v &&& 0xffffffff#64 = v := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat &&& (2^32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

private def addr (base : Val) (n : Nat) : Val := base + BitVec.ofNat 64 n

private def redirect (s : Cpu) (base : Val) (off : Nat) : Cpu :=
  {s with rip := addr base off}

def prefixTrace (base : Val) (s : Cpu) (w : Nat) : List Observation :=
  let offsets := if w = 1 then [3,8,12] else if w = 2 then [3,8,12,14,19,25,67]
    else if w = 4 then [3,8,12,14,19,25,27,32,38,60,65] else
      [3,8,12,14,19,25,27,32,38,40,45,55,58]
  [.fetch base, .read s.regs.rdi 8] ++ offsets.map (fun off => .fetch (addr base off))

structure Selected (base : Val) (s t : Cpu) (w : Nat) : Prop where
  pc : t.rip = base + 72
  live : t.ms = none
  memory : t.mem = s.mem
  data : t.regs.rax = tagged (value s)
  width : t.regs.rcx = BitVec.ofNat 64 w
  frame : t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8}

private theorem canonicalSite (base : Val) (s : Cpu) (entry : Entry base s)
    (i : Nat) (isSite : i ∈ sites) :
    canonical (addr base i) = true := entry.canonicalCode i isSite

set_option maxHeartbeats 2000000 in
private theorem width1 (base : Val) (s : Cpu) (entry : Entry base s)
    (h1 : (value s).toNat < 64) :
    ∃ t, Selected base s t 1 ∧ ∀ n,
      run base (n + 4) s =
        (run base n t).map (fun (u, trace) => (u, prefixTrace base s 1 ++ trace)) := by
  let q1 := redirect ({s with regs := {s.regs with rax := value s}}) base 3
  let q2 := redirect ({q1 with regs := {q1.regs with rcx := 1}}) base 8
  let q3 := redirect ({q2 with flags := Flags.sub .q (value s) 64 q2.flags}) base 12
  let q4 := redirect q3 base 72
  refine ⟨q4, ?_, ?_⟩
  · constructor <;>
      simp [q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, tagged, widthClass,
        h1,  Size.mask, low64, BitVec.and_or_distrib_right, entry.running]
  · intro n
    have at0 := runAt base s ⟨0, by decide⟩ (n + 3)
      (show memoryImage base s.mem = bytes from entry.image)
      (show s.ms = none from entry.running)
      (show s.rip = addr base 0 by simp [redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0
    have step0 : step instructions[0]! s = q1 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [loadInput _ entry.running]
      simp [q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step0
    have at1 := runAt base q1 ⟨1, by decide⟩ (n + 2)
      (show memoryImage base q1.mem = bytes from entry.image)
      (show q1.ms = none from entry.running)
      (show q1.rip = addr base 3 by simp [q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at1
    have step1 : step instructions[1]! q1 = q2 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q1 (show q1.ms = none from entry.running)]
      simp [q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step1
    have at2 := runAt base q2 ⟨2, by decide⟩ (n + 1)
      (show memoryImage base q2.mem = bytes from entry.image)
      (show q2.ms = none from entry.running)
      (show q2.rip = addr base 8 by simp [q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at2
    have step2 : step instructions[2]! q2 = q3 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q2 (show q2.ms = none from entry.running)]
      simp [q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step2
    have at3 := runAt base q3 ⟨3, by decide⟩ (n + 0)
      (show memoryImage base q3.mem = bytes from entry.image)
      (show q3.ms = none from entry.running)
      (show q3.rip = addr base 12 by simp [q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at3
    have step3 : step instructions[3]! q3 = q4 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [taken q3 (show q3.ms = none from entry.running) _ _
        (by simp [q3, q2, q1, redirect, Cc.eval, carry, h1])
        (by simpa [q3, q2, q1, redirect, addr, BitVec.add_assoc] using canonicalSite base s entry 72 (by decide))]
      simp [q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step3
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    simp only [Nat.add_zero]
    cases run base n q4 <;>
      simp [q4, q3, q2, q1, prefixTrace, redirect, addr, observe, Ea.addr, Ea.offset, Regs.get, orState, Cpu.undefBit, entry.entryPC]

set_option maxHeartbeats 2000000 in
private theorem width2 (base : Val) (s : Cpu) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : (value s).toNat < 16384) :
    ∃ t, Selected base s t 2 ∧ ∀ n,
      run base (n + 8) s =
        (run base n t).map (fun (u, trace) => (u, prefixTrace base s 2 ++ trace)) := by
  have vm : value s &&& 0xffffffff#64 = value s := masked32 _ (by omega)
  let q1 := redirect ({s with regs := {s.regs with rax := value s}}) base 3
  let q2 := redirect ({q1 with regs := {q1.regs with rcx := 1}}) base 8
  let q3 := redirect ({q2 with flags := Flags.sub .q (value s) 64 q2.flags}) base 12
  let q4 := redirect q3 base 14
  let q5 := redirect ({q4 with regs := {q4.regs with rcx := 2}}) base 19
  let q6 := redirect ({q5 with flags := Flags.sub .q (value s) 16384 q5.flags}) base 25
  let q7 := redirect q6 base 67
  let q8 := redirect (orState q7 .d 0x4000 5) base 72
  refine ⟨q8, ?_, ?_⟩
  · constructor <;>
      simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, tagged, widthClass,
        h1, h2, vm, Size.mask, low64, BitVec.and_or_distrib_right, entry.running]
  · intro n
    have at0 := runAt base s ⟨0, by decide⟩ (n + 7)
      (show memoryImage base s.mem = bytes from entry.image)
      (show s.ms = none from entry.running)
      (show s.rip = addr base 0 by simp [redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0
    have step0 : step instructions[0]! s = q1 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [loadInput _ entry.running]
      simp [q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step0
    have at1 := runAt base q1 ⟨1, by decide⟩ (n + 6)
      (show memoryImage base q1.mem = bytes from entry.image)
      (show q1.ms = none from entry.running)
      (show q1.rip = addr base 3 by simp [q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at1
    have step1 : step instructions[1]! q1 = q2 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q1 (show q1.ms = none from entry.running)]
      simp [q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step1
    have at2 := runAt base q2 ⟨2, by decide⟩ (n + 5)
      (show memoryImage base q2.mem = bytes from entry.image)
      (show q2.ms = none from entry.running)
      (show q2.rip = addr base 8 by simp [q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at2
    have step2 : step instructions[2]! q2 = q3 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q2 (show q2.ms = none from entry.running)]
      simp [q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step2
    have at3 := runAt base q3 ⟨3, by decide⟩ (n + 4)
      (show memoryImage base q3.mem = bytes from entry.image)
      (show q3.ms = none from entry.running)
      (show q3.rip = addr base 12 by simp [q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at3
    have step3 : step instructions[3]! q3 = q4 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q3 (show q3.ms = none from entry.running) _ _
        (by simp [q3, q2, q1, redirect, Cc.eval, carry, h1])]
      simp [q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step3
    have at4 := runAt base q4 ⟨4, by decide⟩ (n + 3)
      (show memoryImage base q4.mem = bytes from entry.image)
      (show q4.ms = none from entry.running)
      (show q4.rip = addr base 14 by simp [q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at4
    have step4 : step instructions[4]! q4 = q5 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q4 (show q4.ms = none from entry.running)]
      simp [q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step4
    have at5 := runAt base q5 ⟨5, by decide⟩ (n + 2)
      (show memoryImage base q5.mem = bytes from entry.image)
      (show q5.ms = none from entry.running)
      (show q5.rip = addr base 19 by simp [q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at5
    have step5 : step instructions[5]! q5 = q6 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q5 (show q5.ms = none from entry.running)]
      simp [q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step5
    have at6 := runAt base q6 ⟨6, by decide⟩ (n + 1)
      (show memoryImage base q6.mem = bytes from entry.image)
      (show q6.ms = none from entry.running)
      (show q6.rip = addr base 25 by simp [q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at6
    have step6 : step instructions[6]! q6 = q7 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [taken q6 (show q6.ms = none from entry.running) _ _
        (by simp [q6, q5, q4, q3, q2, q1, redirect, Cc.eval, carry, h2])
        (by simpa [q6, q5, q4, q3, q2, q1, redirect, addr, BitVec.add_assoc] using canonicalSite base s entry 67 (by decide))]
      simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step6
    have at7 := runAt base q7 ⟨16, by decide⟩ (n + 0)
      (show memoryImage base q7.mem = bytes from entry.image)
      (show q7.ms = none from entry.running)
      (show q7.rip = addr base 67 by simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at7
    have step7 : step instructions[16]! q7 = q8 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [orTag32 q7 (show q7.ms = none from entry.running)]
      simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step7
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    simp only [Nat.add_zero]
    cases run base n q8 <;>
      simp [q8, q7, q6, q5, q4, q3, q2, q1, prefixTrace, redirect, addr, observe, Ea.addr, Ea.offset, Regs.get, orState, Cpu.undefBit, entry.entryPC]

set_option maxHeartbeats 2000000 in
private theorem width4 (base : Val) (s : Cpu) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : ¬ (value s).toNat < 16384)
    (h4 : (value s).toNat < 1073741824) :
    ∃ t, Selected base s t 4 ∧ ∀ n,
      run base (n + 12) s =
        (run base n t).map (fun (u, trace) => (u, prefixTrace base s 4 ++ trace)) := by
  have vm : value s &&& 0xffffffff#64 = value s := masked32 _ (by omega)
  let q1 := redirect ({s with regs := {s.regs with rax := value s}}) base 3
  let q2 := redirect ({q1 with regs := {q1.regs with rcx := 1}}) base 8
  let q3 := redirect ({q2 with flags := Flags.sub .q (value s) 64 q2.flags}) base 12
  let q4 := redirect q3 base 14
  let q5 := redirect ({q4 with regs := {q4.regs with rcx := 2}}) base 19
  let q6 := redirect ({q5 with flags := Flags.sub .q (value s) 16384 q5.flags}) base 25
  let q7 := redirect q6 base 27
  let q8 := redirect ({q7 with regs := {q7.regs with rcx := 4}}) base 32
  let q9 := redirect ({q8 with flags := Flags.sub .q (value s) 1073741824 q8.flags}) base 38
  let q10 := redirect q9 base 60
  let q11 := redirect (orState q10 .d 0x80000000 5) base 65
  let q12 := redirect q11 base 72
  refine ⟨q12, ?_, ?_⟩
  · constructor <;>
      simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, tagged, widthClass,
        h1, h2, h4, vm, Size.mask, low64, BitVec.and_or_distrib_right, entry.running]
  · intro n
    have at0 := runAt base s ⟨0, by decide⟩ (n + 11)
      (show memoryImage base s.mem = bytes from entry.image)
      (show s.ms = none from entry.running)
      (show s.rip = addr base 0 by simp [redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0
    have step0 : step instructions[0]! s = q1 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [loadInput _ entry.running]
      simp [q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step0
    have at1 := runAt base q1 ⟨1, by decide⟩ (n + 10)
      (show memoryImage base q1.mem = bytes from entry.image)
      (show q1.ms = none from entry.running)
      (show q1.rip = addr base 3 by simp [q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at1
    have step1 : step instructions[1]! q1 = q2 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q1 (show q1.ms = none from entry.running)]
      simp [q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step1
    have at2 := runAt base q2 ⟨2, by decide⟩ (n + 9)
      (show memoryImage base q2.mem = bytes from entry.image)
      (show q2.ms = none from entry.running)
      (show q2.rip = addr base 8 by simp [q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at2
    have step2 : step instructions[2]! q2 = q3 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q2 (show q2.ms = none from entry.running)]
      simp [q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step2
    have at3 := runAt base q3 ⟨3, by decide⟩ (n + 8)
      (show memoryImage base q3.mem = bytes from entry.image)
      (show q3.ms = none from entry.running)
      (show q3.rip = addr base 12 by simp [q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at3
    have step3 : step instructions[3]! q3 = q4 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q3 (show q3.ms = none from entry.running) _ _
        (by simp [q3, q2, q1, redirect, Cc.eval, carry, h1])]
      simp [q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step3
    have at4 := runAt base q4 ⟨4, by decide⟩ (n + 7)
      (show memoryImage base q4.mem = bytes from entry.image)
      (show q4.ms = none from entry.running)
      (show q4.rip = addr base 14 by simp [q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at4
    have step4 : step instructions[4]! q4 = q5 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q4 (show q4.ms = none from entry.running)]
      simp [q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step4
    have at5 := runAt base q5 ⟨5, by decide⟩ (n + 6)
      (show memoryImage base q5.mem = bytes from entry.image)
      (show q5.ms = none from entry.running)
      (show q5.rip = addr base 19 by simp [q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at5
    have step5 : step instructions[5]! q5 = q6 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q5 (show q5.ms = none from entry.running)]
      simp [q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step5
    have at6 := runAt base q6 ⟨6, by decide⟩ (n + 5)
      (show memoryImage base q6.mem = bytes from entry.image)
      (show q6.ms = none from entry.running)
      (show q6.rip = addr base 25 by simp [q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at6
    have step6 : step instructions[6]! q6 = q7 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q6 (show q6.ms = none from entry.running) _ _
        (by simp [q6, q5, q4, q3, q2, q1, redirect, Cc.eval, carry, h2])]
      simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step6
    have at7 := runAt base q7 ⟨7, by decide⟩ (n + 4)
      (show memoryImage base q7.mem = bytes from entry.image)
      (show q7.ms = none from entry.running)
      (show q7.rip = addr base 27 by simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at7
    have step7 : step instructions[7]! q7 = q8 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q7 (show q7.ms = none from entry.running)]
      simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step7
    have at8 := runAt base q8 ⟨8, by decide⟩ (n + 3)
      (show memoryImage base q8.mem = bytes from entry.image)
      (show q8.ms = none from entry.running)
      (show q8.rip = addr base 32 by simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at8
    have step8 : step instructions[8]! q8 = q9 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q8 (show q8.ms = none from entry.running)]
      simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step8
    have at9 := runAt base q9 ⟨9, by decide⟩ (n + 2)
      (show memoryImage base q9.mem = bytes from entry.image)
      (show q9.ms = none from entry.running)
      (show q9.rip = addr base 38 by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at9
    have step9 : step instructions[9]! q9 = q10 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [taken q9 (show q9.ms = none from entry.running) _ _
        (by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, Cc.eval, carry, h4])
        (by simpa [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, BitVec.add_assoc] using canonicalSite base s entry 60 (by decide))]
      simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step9
    have at10 := runAt base q10 ⟨14, by decide⟩ (n + 1)
      (show memoryImage base q10.mem = bytes from entry.image)
      (show q10.ms = none from entry.running)
      (show q10.rip = addr base 60 by simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at10
    have step10 : step instructions[14]! q10 = q11 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [orTag32 q10 (show q10.ms = none from entry.running)]
      simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step10
    have at11 := runAt base q11 ⟨15, by decide⟩ (n + 0)
      (show memoryImage base q11.mem = bytes from entry.image)
      (show q11.ms = none from entry.running)
      (show q11.rip = addr base 65 by simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at11
    have step11 : step instructions[15]! q11 = q12 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [jump q11 (show q11.ms = none from entry.running) _
        (by simpa [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, BitVec.add_assoc] using canonicalSite base s entry 72 (by decide))]
      simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step11
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    rw [at8, step8]
    rw [at9, step9]
    rw [at10, step10]
    rw [at11, step11]
    simp only [Nat.add_zero]
    cases run base n q12 <;>
      simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, prefixTrace, redirect, addr, observe, Ea.addr, Ea.offset, Regs.get, orState, Cpu.undefBit, entry.entryPC]

set_option maxHeartbeats 2000000 in
private theorem width8 (base : Val) (s : Cpu) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : ¬ (value s).toNat < 16384)
    (h4 : ¬ (value s).toNat < 1073741824) :
    ∃ t, Selected base s t 8 ∧ ∀ n,
      run base (n + 14) s =
        (run base n t).map (fun (u, trace) => (u, prefixTrace base s 8 ++ trace)) := by
  let q1 := redirect ({s with regs := {s.regs with rax := value s}}) base 3
  let q2 := redirect ({q1 with regs := {q1.regs with rcx := 1}}) base 8
  let q3 := redirect ({q2 with flags := Flags.sub .q (value s) 64 q2.flags}) base 12
  let q4 := redirect q3 base 14
  let q5 := redirect ({q4 with regs := {q4.regs with rcx := 2}}) base 19
  let q6 := redirect ({q5 with flags := Flags.sub .q (value s) 16384 q5.flags}) base 25
  let q7 := redirect q6 base 27
  let q8 := redirect ({q7 with regs := {q7.regs with rcx := 4}}) base 32
  let q9 := redirect ({q8 with flags := Flags.sub .q (value s) 1073741824 q8.flags}) base 38
  let q10 := redirect q9 base 40
  let q11 := redirect ({q10 with regs := {q10.regs with rcx := 8}}) base 45
  let q12 := redirect ({q11 with regs := {q11.regs with r8 := 0xc000000000000000}}) base 55
  let q13 := redirect (orState q12 .q 0xc000000000000000 3) base 58
  let q14 := redirect q13 base 72
  refine ⟨q14, ?_, ?_⟩
  · constructor <;>
      simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, tagged, widthClass,
        h1, h2, h4,  Size.mask, low64, BitVec.and_or_distrib_right, entry.running]
  · intro n
    have at0 := runAt base s ⟨0, by decide⟩ (n + 13)
      (show memoryImage base s.mem = bytes from entry.image)
      (show s.ms = none from entry.running)
      (show s.rip = addr base 0 by simp [redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0
    have step0 : step instructions[0]! s = q1 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [loadInput _ entry.running]
      simp [q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step0
    have at1 := runAt base q1 ⟨1, by decide⟩ (n + 12)
      (show memoryImage base q1.mem = bytes from entry.image)
      (show q1.ms = none from entry.running)
      (show q1.rip = addr base 3 by simp [q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at1
    have step1 : step instructions[1]! q1 = q2 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q1 (show q1.ms = none from entry.running)]
      simp [q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step1
    have at2 := runAt base q2 ⟨2, by decide⟩ (n + 11)
      (show memoryImage base q2.mem = bytes from entry.image)
      (show q2.ms = none from entry.running)
      (show q2.rip = addr base 8 by simp [q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at2
    have step2 : step instructions[2]! q2 = q3 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q2 (show q2.ms = none from entry.running)]
      simp [q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step2
    have at3 := runAt base q3 ⟨3, by decide⟩ (n + 10)
      (show memoryImage base q3.mem = bytes from entry.image)
      (show q3.ms = none from entry.running)
      (show q3.rip = addr base 12 by simp [q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at3
    have step3 : step instructions[3]! q3 = q4 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q3 (show q3.ms = none from entry.running) _ _
        (by simp [q3, q2, q1, redirect, Cc.eval, carry, h1])]
      simp [q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step3
    have at4 := runAt base q4 ⟨4, by decide⟩ (n + 9)
      (show memoryImage base q4.mem = bytes from entry.image)
      (show q4.ms = none from entry.running)
      (show q4.rip = addr base 14 by simp [q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at4
    have step4 : step instructions[4]! q4 = q5 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q4 (show q4.ms = none from entry.running)]
      simp [q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step4
    have at5 := runAt base q5 ⟨5, by decide⟩ (n + 8)
      (show memoryImage base q5.mem = bytes from entry.image)
      (show q5.ms = none from entry.running)
      (show q5.rip = addr base 19 by simp [q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at5
    have step5 : step instructions[5]! q5 = q6 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q5 (show q5.ms = none from entry.running)]
      simp [q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step5
    have at6 := runAt base q6 ⟨6, by decide⟩ (n + 7)
      (show memoryImage base q6.mem = bytes from entry.image)
      (show q6.ms = none from entry.running)
      (show q6.rip = addr base 25 by simp [q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at6
    have step6 : step instructions[6]! q6 = q7 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q6 (show q6.ms = none from entry.running) _ _
        (by simp [q6, q5, q4, q3, q2, q1, redirect, Cc.eval, carry, h2])]
      simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step6
    have at7 := runAt base q7 ⟨7, by decide⟩ (n + 6)
      (show memoryImage base q7.mem = bytes from entry.image)
      (show q7.ms = none from entry.running)
      (show q7.rip = addr base 27 by simp [q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at7
    have step7 : step instructions[7]! q7 = q8 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q7 (show q7.ms = none from entry.running)]
      simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step7
    have at8 := runAt base q8 ⟨8, by decide⟩ (n + 5)
      (show memoryImage base q8.mem = bytes from entry.image)
      (show q8.ms = none from entry.running)
      (show q8.rip = addr base 32 by simp [q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at8
    have step8 : step instructions[8]! q8 = q9 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [cmpReg q8 (show q8.ms = none from entry.running)]
      simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step8
    have at9 := runAt base q9 ⟨9, by decide⟩ (n + 4)
      (show memoryImage base q9.mem = bytes from entry.image)
      (show q9.ms = none from entry.running)
      (show q9.rip = addr base 38 by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at9
    have step9 : step instructions[9]! q9 = q10 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [notTaken q9 (show q9.ms = none from entry.running) _ _
        (by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, Cc.eval, carry, h4])]
      simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step9
    have at10 := runAt base q10 ⟨10, by decide⟩ (n + 3)
      (show memoryImage base q10.mem = bytes from entry.image)
      (show q10.ms = none from entry.running)
      (show q10.rip = addr base 40 by simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at10
    have step10 : step instructions[10]! q10 = q11 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [movD q10 (show q10.ms = none from entry.running)]
      simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step10
    have at11 := runAt base q11 ⟨11, by decide⟩ (n + 2)
      (show memoryImage base q11.mem = bytes from entry.image)
      (show q11.ms = none from entry.running)
      (show q11.rip = addr base 45 by simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at11
    have step11 : step instructions[11]! q11 = q12 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [moveTag q11 (show q11.ms = none from entry.running)]
      simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step11
    have at12 := runAt base q12 ⟨12, by decide⟩ (n + 1)
      (show memoryImage base q12.mem = bytes from entry.image)
      (show q12.ms = none from entry.running)
      (show q12.rip = addr base 55 by simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at12
    have step12 : step instructions[12]! q12 = q13 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [orTag64 q12 (show q12.ms = none from entry.running)]
      simp [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step12
    have at13 := runAt base q13 ⟨13, by decide⟩ (n + 0)
      (show memoryImage base q13.mem = bytes from entry.image)
      (show q13.ms = none from entry.running)
      (show q13.rip = addr base 58 by simp [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, entry.entryPC])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at13
    have step13 : step instructions[13]! q13 = q14 := by
      simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [jump q13 (show q13.ms = none from entry.running) _
        (by simpa [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, BitVec.add_assoc] using canonicalSite base s entry 72 (by decide))]
      simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, redirect, addr, orState, Cpu.undefBit, Regs.get, Regs.set, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at step13
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    rw [at8, step8]
    rw [at9, step9]
    rw [at10, step10]
    rw [at11, step11]
    rw [at12, step12]
    rw [at13, step13]
    simp only [Nat.add_zero]
    cases run base n q14 <;>
      simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, prefixTrace, redirect, addr, observe, Ea.addr, Ea.offset, Regs.get, orState, Cpu.undefBit, entry.entryPC]

/-- All four fetched classification paths reach the capacity check with the
shortest width and tagged value. Their observation prefix depends on the
input address and public width. -/
theorem selected (base : Val) (s : Cpu) (entry : Entry base s) :
    let w := widthClass (value s)
    let fuel := if w = 1 then 4 else if w = 2 then 8 else if w = 4 then 12 else 14
    ∃ t, Selected base s t w ∧ ∀ n,
      run base (n + fuel) s =
        (run base n t).map (fun (u, trace) => (u, prefixTrace base s w ++ trace)) := by
  by_cases h1 : (value s).toNat < 64
  · simpa [widthClass, h1] using width1 base s entry h1
  by_cases h2 : (value s).toNat < 16384
  · simpa [widthClass, h1, h2] using width2 base s entry h1 h2
  by_cases h4 : (value s).toNat < 1073741824
  · simpa [widthClass, h1, h2, h4] using width4 base s entry h1 h2 h4
  · simpa [widthClass, h1, h2, h4] using width8 base s entry h1 h2 h4

private theorem cmpAvailable (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ s =
      {s with flags := Flags.sub .q s.regs.rcx (available s) s.flags, rip := s.rip + 3} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, low64, available]

private theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have zero : (Flags.sub .q a b f).zf = decide (a.toNat = b.toNat) := by
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.uval, Value.trunc, Size.mask, low64]
    by_cases h : a = b
    · simp [h]
    · have nz : a - b ≠ 0#64 := by
        intro eq
        apply h
        bv_omega
      have ne : a.toNat ≠ b.toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
      simp [nz, ne]
  simp only [Cc.eval, carry, zero]
  by_cases less : a.toNat < b.toNat <;> by_cases equal : a.toNat = b.toNat <;>
    simp [less, equal] <;> omega

private theorem returnStep (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem smallWidth (v : Val) : widthClass v < 2^64 := by
  unfold widthClass
  split <;> try decide
  split <;> try decide
  split <;> decide

/-- The fetched capacity test and its public branch observation. -/
theorem capacity (base : Val) (s q : Cpu) (e : Entry base s)
    (picked : Selected base s q (widthClass (value s))) (n : Nat) :
    let enough := fits (value s) (available s)
    let check := { q with
      flags := Flags.sub .q q.regs.rcx (available s) q.flags
      rip := addr base (if enough then 77 else 100)}
    run base (n + 2) q =
      (run base n check).map (fun (t, trace) =>
        (t, [.fetch (addr base 72), .read s.regs.rsi 8, .fetch (addr base 75)] ++ trace)) := by
  have rsi : q.regs.rsi = s.regs.rsi := by simpa only using congrArg (fun regs : Regs => regs.rsi) picked.frame
  have sameCap : available q = available s := by simp [available, picked.memory, rsi]
  let c := {q with flags := Flags.sub .q q.regs.rcx (available s) q.flags, rip := addr base 75}
  have at0 := runAt base q ⟨17, by decide⟩ (n + 1)
    (show memoryImage base q.mem = bytes by rw [picked.memory, e.image]) picked.live picked.pc
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0
  have first : step instructions[17]! q = c := by
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [cmpAvailable q picked.live, sameCap, picked.pc]
    simp [c, addr, BitVec.add_assoc]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at first
  have at1 := runAt base c ⟨18, by decide⟩ n
    (show memoryImage base c.mem = bytes by simp [c, picked.memory, e.image])
    (show c.ms = none from picked.live) (by rfl)
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at1
  have test : Cc.eval .a c.flags = !fits (value s) (available s) := by
    simp only [c, above, picked.width, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (smallWidth (value s)), fits]
    by_cases h : widthClass (value s) ≤ (available s).toNat <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  rw [at0, first, at1]
  let v := fits (value s) (available s)
  change Cc.eval .a c.flags = !v at test
  change _ = (run base n {q with
    flags := Flags.sub .q q.regs.rcx (available s) q.flags
    rip := addr base (if v then 77 else 100)}).map _
  cases h : v
  · have target : canonical (c.rip + 2#64 + 23#64) = true := by
      simpa [c, addr, BitVec.add_assoc] using canonicalSite base s e 100 (by decide)
    rw [taken c picked.live .a 23 (by simpa [h] using test) target]
    have pc : c.rip + 2#64 + (23 : Val) = addr base 100 := by simp [c, addr, BitVec.add_assoc]
    simp only [h, Bool.false_eq_true, if_false, pc]
    change (Option.map _ (Option.map _ (run base n {c with rip := addr base 100}))) =
      Option.map _ (run base n {c with rip := addr base 100})
    cases run base n {c with rip := addr base 100} <;>
      simp [c, addr, observe, Ea.addr, Ea.offset, Regs.get, picked.pc, rsi]
  · rw [notTaken c picked.live .a 23 (by simpa [h] using test)]
    have pc : c.rip + (2 : Val) = addr base 77 := by simp [c, addr, BitVec.add_assoc]
    simp only [h, if_true, pc]
    change (Option.map _ (Option.map _ (run base n {c with rip := addr base 77}))) =
      Option.map _ (run base n {c with rip := addr base 77})
    cases run base n {c with rip := addr base 77} <;>
      simp [c, addr, observe, Ea.addr, Ea.offset, Regs.get, picked.pc, rsi]

/-- Insufficient capacity returns status 1 with no memory writes. -/
theorem short (base : Val) (s : Cpu) (e : Entry base s)
    (small : fits (value s) (available s) = false) :
    ∃ t, final base s = some (t, prefixTrace base s (widthClass (value s)) ++
      [.fetch (addr base 72), .read s.regs.rsi 8, .fetch (addr base 75),
       .fetch (addr base 100), .fetch (addr base 105), .read s.regs.rsp 8,
       .returnTo (s.mem.readSize .q s.regs.rsp)]) ∧
      t.regs.rax = 1 ∧ t.mem = s.mem ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.ms = none ∧ t.regs = {s.regs with
        rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8} := by
  obtain ⟨q, picked, classify⟩ := selected base s e
  have sp : q.regs.rsp = s.regs.rsp := by
    simpa only using congrArg (fun regs : Regs => regs.rsp) picked.frame
  let a := {q with flags := Flags.sub .q q.regs.rcx (available s) q.flags, rip := addr base 100}
  let b := {a with regs := {a.regs with rax := 1}, rip := addr base 105}
  let t := {b with
    regs := {b.regs with rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp}
  refine ⟨t, ?_, rfl, picked.memory, rfl, picked.live, ?_⟩
  · have branch := capacity base s q e picked 2
    simp only [small, Bool.false_eq_true, if_false] at branch
    change run base 4 q = (run base 2 a).map _ at branch
    have mov := runAt base a ⟨27, by decide⟩ 1
      (show memoryImage base a.mem = bytes by simp [a, picked.memory, e.image])
      picked.live (by rfl)
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at mov
    have movStep : step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ a = b := by
      rw [movD a picked.live]
      simp [a, b, Regs.set, addr, BitVec.add_assoc]
    have ret := runAt base b ⟨28, by decide⟩ 0
      (show memoryImage base b.mem = bytes by simp [a, b, picked.memory, e.image])
      picked.live (by rfl)
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at ret
    have can : canonical (b.mem.readSize .q b.regs.rsp) = true := by
      simpa [a, b, sp, picked.memory] using e.canonicalReturn
    have retStep : step ⟨.ret, 1⟩ b = t := by
      rw [returnStep b picked.live can]
      simp [t, b, a, sp, picked.memory]
    simp only [final, fuel, small, Bool.false_eq_true, if_false, Nat.add_comm _ 4]
    rw [classify 4, branch, mov, movStep, ret, retStep]
    simp [run, observe, a, b, sp, picked.memory]
  · have frame := picked.frame
    cases hq : q.regs
    rw [hq] at frame
    simp [t, b, a, hq, frame]

#print axioms decode_image
#print axioms sites_cover_image
#print axioms selected
#print axioms capacity
#print axioms short

end Quic.Vput.X86_64
