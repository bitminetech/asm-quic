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

def addr (base : Val) (n : Nat) : Val := base + BitVec.ofNat 64 n

private def redirect (s : Cpu) (base : Val) (off : Nat) : Cpu :=
  {s with rip := addr base off}

def prefixTrace (base : Val) (s : Cpu) (w : Nat) : List Observation :=
  let offsets := if w = 1 then [3,8,12] else if w = 2 then [3,8,12,14,19,25,67]
    else if w = 4 then [3,8,12,14,19,25,27,32,38,60,65] else
      [3,8,12,14,19,25,27,32,38,40,45,55,58]
  [.fetch base, .read s.regs.rdi 8] ++ offsets.map (fun off => .fetch (addr base off))

def retained (s : Cpu) := (s.flags.df, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

structure Selected (base : Val) (s t : Cpu) (w : Nat) : Prop where
  pc : t.rip = base + 72
  live : t.ms = none
  memory : t.mem = s.mem
  data : t.regs.rax = tagged (value s)
  width : t.regs.rcx = BitVec.ofNat 64 w
  ambient : retained t = retained s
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
  · constructor <;> first | rfl |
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
  · constructor <;> first | rfl |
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
  · constructor <;> first | rfl |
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
  · constructor <;> first | rfl |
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
        rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8} ∧
      retained t = retained s := by
  obtain ⟨q, picked, classify⟩ := selected base s e
  have sp : q.regs.rsp = s.regs.rsp := by
    simpa only using congrArg (fun regs : Regs => regs.rsp) picked.frame
  let a := {q with flags := Flags.sub .q q.regs.rcx (available s) q.flags, rip := addr base 100}
  let b := {a with regs := {a.regs with rax := 1}, rip := addr base 105}
  let t := {b with
    regs := {b.regs with rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp}
  refine ⟨t, ?_, rfl, picked.memory, rfl, picked.live, ?_, picked.ambient⟩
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

private theorem writeWidth (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rcx, rip := s.rip + 3} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, low64]

private theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1}
        flags := Flags.sub .q s.regs.rcx 1 s.flags
        rip := s.rip + 4} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Value.writeView, Flags.subResult, Size.mask, low64]

private theorem writeWireByte (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax), 4⟩ s =
      {s with
        mem := s.mem.write (s.regs.rdx + s.regs.rcx + 8) (s.regs.rax.setWidth 8)
        rip := s.rip + 4} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, Mem.writeSize, Mem.writeN, Scale.toVal]
  exact congrArg (s.mem.write _) (BitVec.and_allOnes)

private def shiftState (s : Cpu) : Cpu :=
  let result := s.regs.rax >>> 8
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with rax := result}
    flags := Flags.shiftFlags .shr .q s.regs.rax result 8 cf ofl af s.flags
    rip := s.rip + 4}

private theorem shiftEight (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 8), 4⟩ s = shiftState s := by
  simp [shiftState, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, low64]

private def testState (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  {q with flags := Flags.logic .q s.regs.rcx af s.flags, rip := s.rip + 3}

private theorem testCount (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = testState s := by
  simp [testState, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Value.trunc, Size.mask, low64]

private theorem again (s : Cpu) :
    Cc.eval .ne (testState s).flags = !(s.regs.rcx == 0#64) := by
  simp [Cc.eval, testState, Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc, Value.uval, Size.mask, low64]

private def clearState (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  {q with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2}

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clearState s := by
  simp [clearState, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private theorem patchImage (base : Val) (m m' : Mem)
    (image : memoryImage base m = bytes)
    (same : ∀ i < bytes.length, m'.read (addr base i) = m.read (addr base i)) :
    memoryImage base m' = bytes := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (same i (List.mem_range.mp hi))

private def beforeByte (base : Val) (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rcx := BitVec.ofNat 64 n}
    flags := Flags.sub .q s.regs.rcx 1 s.flags
    rip := addr base 84}

private def afterByte (base : Val) (s : Cpu) (n : Nat) : Cpu :=
  {beforeByte base s n with
    mem := s.mem.write (wireAddress s.regs.rdx n) (s.regs.rax.setWidth 8)
    rip := addr base 88}

private def byteState (base : Val) (s : Cpu) (n : Nat) : Cpu :=
  redirect (testState (shiftState (afterByte base s n))) base (if n = 0 then 97 else 80)

def byteTrace (base out : Val) (n : Nat) : List Observation :=
  [.fetch (addr base 80), .fetch (addr base 84), .write (wireAddress out n) 1,
   .fetch (addr base 88), .fetch (addr base 92), .fetch (addr base 95)]

private theorem offsetAddress (p : Val) (n : Nat) :
    p + BitVec.ofNat 64 n + 8#64 = wireAddress p n := by
  rw [wireAddress, BitVec.ofNat_add]
  ac_rfl

set_option maxHeartbeats 2000000 in
private theorem runByte (base : Val) (s : Cpu) (n fuel : Nat)
    (small : n < 8) (live : s.ms = none) (image : memoryImage base s.mem = bytes)
    (pc : s.rip = addr base 80) (count : s.regs.rcx = BitVec.ofNat 64 (n + 1))
    (apart : ∀ i < bytes.length, addr base i ≠ wireAddress s.regs.rdx n)
    (againCanonical : canonical (addr base 80) = true) :
    run base (fuel + 5) s = (run base fuel (byteState base s n)).map
      (fun (t, trace) => (t, byteTrace base s.regs.rdx n ++ trace)) := by
  let a := beforeByte base s n
  let b := afterByte base s n
  let c := shiftState b
  let d := testState c
  have aLive : a.ms = none := live
  have bLive : b.ms = none := live
  have cLive : c.ms = none := live
  have dLive : d.ms = none := live
  have bImage : memoryImage base b.mem = bytes :=
    patchImage base s.mem b.mem image fun i hi => Mem.read_write_ne _ _ _ _ (apart i hi)
  have at0 := runAt base s ⟨20, by decide⟩ (fuel + 4) image live pc
  have at1 := runAt base a ⟨21, by decide⟩ (fuel + 3) image aLive (by rfl)
  have at2 := runAt base b ⟨22, by decide⟩ (fuel + 2) bImage bLive (by rfl)
  have at3 := runAt base c ⟨23, by decide⟩ (fuel + 1) bImage cLive
    (show c.rip = addr base 92 by simp [c, b, afterByte, shiftState, Cpu.undefBit, addr, BitVec.add_assoc])
  have at4 := runAt base d ⟨24, by decide⟩ fuel bImage dLive
    (show d.rip = addr base 95 by simp [d, c, b, afterByte, testState, shiftState, Cpu.undefBit, addr, BitVec.add_assoc])
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0 at1 at2 at3 at4
  have e0 : step ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ s = a := by
    rw [decrement s live]
    simp [a, beforeByte, count, BitVec.ofNat_add, pc, addr, BitVec.add_assoc, BitVec.add_sub_cancel]
  have e1 : step ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax), 4⟩ a = b := by
    rw [writeWireByte a aLive]
    simp [a, b, beforeByte, afterByte, offsetAddress, addr, BitVec.add_assoc]
    rw [← BitVec.add_assoc, offsetAddress]
  have e4 : step ⟨.jcc .ne (-17), 2⟩ d = byteState base s n := by
    have flag : Cc.eval .ne d.flags = decide (n ≠ 0) := by
      change Cc.eval .ne (testState c).flags = _
      rw [again]
      have cv : c.regs.rcx = BitVec.ofNat 64 n := rfl
      rw [cv]
      by_cases z : n = 0
      · simp [z]
      · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
          intro eq
          have eq := congrArg BitVec.toNat eq
          simp [Nat.mod_eq_of_lt (by omega : n < 2^64)] at eq
          exact z eq
        simp [nz, z]
    by_cases z : n = 0
    · rw [notTaken d dLive .ne (-17) (by simp [flag, z])]
      simp [byteState, redirect, z, d, c, b, afterByte, testState, shiftState, Cpu.undefBit, addr, BitVec.add_assoc]
    · have target : canonical (d.rip + 2#64 + (-17 : Val)) = true := by
        simpa [d, c, b, afterByte, testState, shiftState, Cpu.undefBit, addr, BitVec.add_assoc] using againCanonical
      rw [taken d dLive .ne (-17) (by simp [flag, z]) target]
      simp [byteState, redirect, z, d, c, b, afterByte, testState, shiftState, Cpu.undefBit, addr, BitVec.add_assoc]
  rw [at0, e0, at1, e1, at2, shiftEight b bLive, at3, testCount c cLive, at4, e4]
  cases run base fuel (byteState base s n) <;>
    simp [pc, byteTrace, observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal, offsetAddress,
      a, b, c, d, beforeByte, afterByte, testState, shiftState, Cpu.undefBit, addr, BitVec.add_assoc]
  rw [← BitVec.add_assoc, offsetAddress]

private def loopMemory (out : Val) : Nat → Val → Mem → Mem
  | 0, _, m => m
  | n + 1, v, m => loopMemory out n (v >>> 8) (m.write (wireAddress out n) (v.setWidth 8))

def successTrace (base out sp target : Val) : Nat → List Observation
  | 0 => [.fetch (addr base 97), .fetch (addr base 99), .read sp 8, .returnTo target]
  | n + 1 => byteTrace base out n ++ successTrace base out sp target n

private structure Success (s t : Cpu) (n : Nat) : Prop where
  live : t.ms = none
  status : t.regs.rax = 0
  memory : t.mem = loopMemory s.regs.rdx n s.regs.rax s.mem
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  ambient : retained t = retained s
  frame : t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, rsp := s.regs.rsp + 8}

private theorem retValue (m : Mem) (out sp : Val) (i : Nat) (v : BitVec 8)
    (apart : ∀ j < 8, addr sp j ≠ wireAddress out i) :
    (m.write (wireAddress out i) v).readSize .q sp = m.readSize .q sp := by
  apply Mem.readN_congr
  intro j hj
  exact Mem.read_write_ne _ _ _ _ (apart j hj)

private theorem runSuccess (base : Val) (s : Cpu) (n : Nat)
    (small : n ≤ 8) (live : s.ms = none) (image : memoryImage base s.mem = bytes)
    (pc : s.rip = addr base (if n = 0 then 97 else 80))
    (count : s.regs.rcx = BitVec.ofNat 64 n)
    (apartCode : ∀ i < n, ∀ j < bytes.length, addr base j ≠ wireAddress s.regs.rdx i)
    (apartStack : ∀ i < n, ∀ j < 8, addr s.regs.rsp j ≠ wireAddress s.regs.rdx i)
    (againCanonical : canonical (addr base 80) = true)
    (retCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, run base (2 + 5 * n) s =
      some (t, successTrace base s.regs.rdx s.regs.rsp (s.mem.readSize .q s.regs.rsp) n) ∧
      Success s t n := by
  induction n generalizing s with
  | zero =>
    let a := clearState s
    let t := {a with
      regs := {a.regs with rsp := s.regs.rsp + 8}
      rip := s.mem.readSize .q s.regs.rsp}
    have at0 := runAt base s ⟨25, by decide⟩ 1 image live (by simpa using pc)
    have at1 := runAt base a ⟨26, by decide⟩ 0 image live
      (show a.rip = addr base 99 by simp [a, clearState, Cpu.undefBit, pc, addr, BitVec.add_assoc])
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at at0 at1
    have last : step ⟨.ret, 1⟩ a = t := returnStep a live retCanonical
    refine ⟨t, ?_, ⟨live, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [at0, clearStatus s live, at1, last]
    simp [run, successTrace, observe, a, clearState, Cpu.undefBit, pc, addr, BitVec.add_assoc]
  | succ n ih =>
    let a := byteState base s n
    have hs : n < 8 := by omega
    have sp : a.regs.rsp = s.regs.rsp := rfl
    have out : a.regs.rdx = s.regs.rdx := rfl
    have data : a.regs.rax = s.regs.rax >>> 8 := rfl
    have ret : a.mem.readSize .q a.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      retValue s.mem s.regs.rdx s.regs.rsp n _ (apartStack n (by omega))
    obtain ⟨t, execution, done⟩ := ih a (by omega) live
      (patchImage base s.mem a.mem image fun i hi => Mem.read_write_ne _ _ _ _ (apartCode n (by omega) i hi))
      rfl rfl (fun i hi => apartCode i (by omega)) (fun i hi => apartStack i (by omega))
      (by rwa [ret])
    refine ⟨t, ?_, ⟨done.live, done.status, ?_, done.pc.trans ret, done.ambient, ?_⟩⟩
    · rw [show 2 + 5 * (n + 1) = 2 + 5 * n + 5 by omega,
        runByte base s n (2 + 5 * n) hs live image (by simpa using pc) count
          (apartCode n (by omega)) againCanonical]
      change (run base (2 + 5 * n) a).map _ = _
      rw [execution, ret, out, sp]
      rfl
    · rw [done.memory, out, data]
      rfl
    · rw [done.frame]
      rfl

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

private theorem addressApart (x y : Quic.Baseline.Region) (xv : x.Valid) (yv : y.Valid)
    (sep : x.Disjoint y) {i j : Nat} (hi : i < x.size) (hj : j < y.size) :
    addr x.base i ≠ addr y.base j := by
  have hx := xv
  have hy := yv
  unfold Quic.Baseline.Region.Valid at hx hy
  have inside (r : Quic.Baseline.Region) (valid : r.Valid) (k : Nat) (hk : k < r.size) :
      r.Contains (addr r.base k) := by
    unfold Quic.Baseline.Region.Valid at valid
    unfold Quic.Baseline.Region.Contains
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : r.base.toNat + k < 2^64)]
    omega
  intro same
  have yin := inside y yv j hj
  rw [← same] at yin
  exact sep _ (inside x xv i hi) yin

theorem widths (v : Val) :
    widthClass v = 1 ∨ widthClass v = 2 ∨ widthClass v = 4 ∨ widthClass v = 8 := by
  unfold widthClass
  repeat' first | split | simp

def tailTrace (base : Val) (s : Cpu) (w : Nat) (enough : Bool) : List Observation :=
  [.fetch (addr base 72), .read s.regs.rsi 8, .fetch (addr base 75)] ++
  if enough then [.fetch (addr base 77), .write s.regs.rdx 8] ++
    successTrace base s.regs.rdx s.regs.rsp (s.mem.readSize .q s.regs.rsp) w
  else [.fetch (addr base 100), .fetch (addr base 105), .read s.regs.rsp 8,
    .returnTo (s.mem.readSize .q s.regs.rsp)]

private theorem long (base : Val) (s : Cpu) (e : Entry base s)
    (enough : fits (value s) (available s) = true) :
    let w := widthClass (value s)
    ∃ t, final base s = some (t, prefixTrace base s w ++ tailTrace base s w true) ∧
      t.regs.rax = 0 ∧ t.mem = loopMemory s.regs.rdx w (tagged (value s))
        (s.mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 w)) ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8} ∧
      retained t = retained s := by
  intro w
  obtain ⟨q, picked, classify⟩ := selected base s e
  have sp : q.regs.rsp = s.regs.rsp := by
    simpa only using congrArg (fun regs : Regs => regs.rsp) picked.frame
  have out : q.regs.rdx = s.regs.rdx := by
    simpa only using congrArg (fun regs : Regs => regs.rdx) picked.frame
  have size : 0 < w ∧ w ≤ 8 := by
    rcases widths (value s) with h|h|h|h <;> change 0 < widthClass (value s) ∧ widthClass (value s) ≤ 8 <;> omega
  let a := {q with flags := Flags.sub .q q.regs.rcx (available s) q.flags, rip := addr base 77}
  let b := {a with
    mem := s.mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 w)
    rip := addr base 80}
  have csep {i j : Nat} (hi : i < bytes.length) (hj : j < 16) :
      addr base i ≠ addr s.regs.rdx j :=
    addressApart _ _ e.codeRegion e.outputRegion e.codeOutput hi hj
  have ssep {i j : Nat} (hi : i < 8) (hj : j < 16) :
      addr s.regs.rsp i ≠ addr s.regs.rdx j :=
    addressApart _ _ e.returnRegion e.outputRegion e.returnOutput hi hj
  have ret : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change _ = _
    have hb : b.regs.rsp = s.regs.rsp := sp
    rw [hb]
    apply Mem.readN_congr
    intro i hi
    exact writeN_frame s.mem _ _ _ 8 (fun j hj => ssep hi (by omega))
  obtain ⟨t, ran, finish⟩ := runSuccess base b w size.2 picked.live
    (patchImage base s.mem b.mem e.image fun i hi =>
      writeN_frame s.mem _ _ _ 8 (fun j hj => csep hi (by omega)))
    (by change addr base 80 = _; simp [show w ≠ 0 by omega]) picked.width
    (fun i hi j hj => by change addr base j ≠ wireAddress q.regs.rdx i; rw [out]; exact csep hj (by omega))
    (fun i hi j hj => by change addr q.regs.rsp j ≠ wireAddress q.regs.rdx i; rw [sp, out]; exact ssep hj (by omega))
    (canonicalSite base s e 80 (by decide)) (by rw [ret]; exact e.canonicalReturn)
  refine ⟨t, ?_, finish.status, ?_, finish.pc.trans ret, finish.live, ?_, finish.ambient.trans picked.ambient⟩
  · have cap := capacity base s q e picked (3 + 5 * w)
    simp only [enough, if_true] at cap
    change run base (3 + 5 * w + 2) q = (run base (3 + 5 * w) a).map _ at cap
    have launch := runAt base a ⟨19, by decide⟩ (2 + 5 * w)
      (show memoryImage base a.mem = bytes by simp [a, picked.memory, e.image]) picked.live (by rfl)
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at launch
    have write : step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ a = b := by
      rw [writeWidth a picked.live]
      simp [a, b, picked.memory, out, picked.width, addr, BitVec.add_assoc, w]
    unfold final fuel
    change run base ((if w = 1 then 4 else if w = 2 then 8 else if w = 4 then 12 else 14) +
      (if fits (value s) (available s) then 5 + 5 * w else 4)) s = _
    simp only [enough, if_true]
    rw [Nat.add_comm, classify (5 + 5 * w), show 5 + 5 * w = 3 + 5 * w + 2 by omega, cap,
      show 3 + 5 * w = 2 + 5 * w + 1 by omega, launch, write, ran, ret]
    simp [tailTrace, observe, a, b, addr, Ea.addr, Ea.offset, Regs.get, out, sp, w]
  · rw [finish.memory]
    change loopMemory q.regs.rdx w q.regs.rax b.mem = _
    rw [out, picked.data]
  · have bRegs : b.regs = q.regs := rfl
    have frame := picked.frame
    rw [finish.frame, bRegs, frame]

private theorem loop_frame (m : Mem) (out data a : Val) (n : Nat)
    (apart : ∀ i < n, a ≠ wireAddress out i) :
    (loopMemory out n data m).read a = m.read a := by
  induction n generalizing m data with
  | zero => rfl
  | succ n ih =>
    rw [loopMemory, ih _ _ (fun i hi => apart i (by omega)), Mem.read_write_ne]
    exact apart n (by omega)

private theorem off_ne (base : Val) {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (ne : a ≠ b) : addr base a ≠ addr base b := by
  intro eq
  have eq := congrArg (fun x => x - base) eq
  simp only [addr, BitVec.add_comm base, BitVec.add_sub_cancel] at eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

private theorem loop_byte (m : Mem) (out data : Val) {n i : Nat}
    (bound : n ≤ 8) (position : i < n) :
    (loopMemory out n data m).read (wireAddress out i) =
      (lowByte data (n - 1 - i)).toBitVec := by
  induction n generalizing m data with
  | zero => omega
  | succ n ih =>
    rw [loopMemory]
    by_cases h : i = n
    · subst i
      have apart : ∀ j < n, wireAddress out n ≠ wireAddress out j := by
        intro j hj
        exact off_ne out (a := 8 + n) (b := 8 + j) (by omega) (by omega) (by omega)
      rw [loop_frame _ _ _ _ _ apart]
      simp [lowByte, Mem.read, Mem.write]
    · have smaller : i < n := by omega
      rw [ih _ _ (by omega) smaller]
      rw [show n + 1 - 1 - i = n - i by omega]
      have count : 8 * (n - i) = 8 + 8 * (n - 1 - i) := by omega
      simp only [lowByte, UInt8.toBitVec_ofBitVec, count, BitVec.shiftRight_add]

private theorem loop_width (m : Mem) (out data : Val) {w : Nat}
    (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    (loopMemory out w data (m.writeSize .q out (BitVec.ofNat 64 w))).readSize .q out = BitVec.ofNat 64 w := by
  have small : w ≤ 8 := by rcases width with h|h|h|h <;> omega
  have header : (loopMemory out w data (m.writeSize .q out (BitVec.ofNat 64 w))).readSize .q out =
      (m.writeSize .q out (BitVec.ofNat 64 w)).readSize .q out := by
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    exact loop_frame _ _ _ _ _ (fun i hi => off_ne out (a := j) (b := 8 + i) (by omega) (by omega) (by omega))
  rw [header]
  have offsets (a b : Val) (ne : a ≠ b) : out + a ≠ out + b := by
    intro eq
    apply ne
    have eq := congrArg (fun x => x - out) eq
    simpa only [BitVec.add_comm out, BitVec.add_sub_cancel] using eq
  rcases width with rfl|rfl|rfl|rfl <;>
    simp [Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN, Mem.read, Mem.write,
      Mem.read_write_ne, Size.bytes, offsets, BitVec.add_assoc]

private def outputMem (s : Cpu) : Mem :=
  let w := widthClass (value s)
  loopMemory s.regs.rdx w (tagged (value s))
    (s.mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 w))

theorem expectedRun (base : Val) (s : Cpu) (e : Entry base s) :
    let enough := fits (value s) (available s)
    let w := widthClass (value s)
    ∃ t, final base s = some (t, prefixTrace base s w ++ tailTrace base s w enough) ∧
      t.regs.rax = (if enough then 0 else 1) ∧ t.mem = (if enough then outputMem s else s.mem) ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8} ∧
      retained t = retained s := by
  dsimp only
  cases h : fits (value s) (available s)
  · simpa [tailTrace, List.append_assoc] using short base s e h
  · exact long base s e h

private theorem termination : TerminationGuarantee := by
  intro base s entry
  obtain ⟨t, run, _⟩ := expectedRun base s entry
  rw [run]
  rfl

private theorem reference : ReferenceGuarantee := by
  intro base s entry t trace exec
  obtain ⟨u, run, status, mem, _⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  rw [result_cases]
  cases h : fits (value s) (available s)
  · simpa [h] using And.intro status mem
  · simp only [h, if_true] at status mem ⊢
    refine ⟨status, ?_, ?_⟩
    · rw [mem, loopBytes_length]
      exact loop_width _ _ _ (widths _)
    · intro i hi
      have pos : i < widthClass (value s) := by simpa only [loopBytes_length] using hi
      rw [mem, loopBytes_get _ pos]
      apply loop_byte
      · rcases widths (value s) with h|h|h|h <;> omega
      · exact pos

private theorem preservesOutside : FrameGuarantee := by
  intro base s entry t trace exec a apart
  obtain ⟨u, run, _, mem, _⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  split at mem
  · rw [mem]
    unfold outputMem
    rw [loop_frame _ _ _ _ _ (fun i hi => apart (8+i) (by omega))]
    exact writeN_frame _ _ _ _ 8 (fun j hj => apart j (by omega))
  · rw [mem]

private theorem call : CallGuarantee := by
  intro base s entry t trace exec
  obtain ⟨u, run, _, _, pc, live, frame, _⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  exact ⟨pc, live, frame⟩

private theorem publicTrace : PublicTrace := by
  rintro base _ s u entry_s entry_u ⟨rfl, input, cap, out, stack, target, width, available⟩
  obtain ⟨t, run, _⟩ := expectedRun base s entry_s
  obtain ⟨v, ran, _⟩ := expectedRun base u entry_u
  rw [run, ran]
  have target' : s.mem.readSize .q u.regs.rsp = u.mem.readSize .q u.regs.rsp :=
    (congrArg (s.mem.readSize .q) stack).symm.trans target
  simp [prefixTrace, tailTrace, input, cap, out, stack, target', width, available, fits]

theorem equal : EqualExpected := by
  exact ⟨reference, termination, reference, reference, reference, reference, preservesOutside,
    preservesOutside, preservesOutside, preservesOutside, preservesOutside, preservesOutside,
    preservesOutside, call, call, preservesOutside, call, termination, termination,
    publicTrace, publicTrace, publicTrace, publicTrace, reference, publicTrace,
    call, reference, preservesOutside, call⟩

#print axioms equal
#print axioms decode_image
#print axioms sites_cover_image
#print axioms selected
#print axioms capacity
#print axioms short

end Quic.Vput.X86_64
