import Requirements.QuicPNDecodeX86_64Fixed

namespace Quic.PNDecode.X86_64Fixed
open X86

private def ops : List Instr :=
  [⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩,
   ⟨.mov .q (.reg .rsi) (.imm 4611686018427387904), 10⟩,
   ⟨.mov .d (.reg .r9) (.imm 1), 6⟩,
   ⟨.shift .shl .q (.reg .r9) .cl, 3⟩,
   ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩,
   ⟨.shift .shr .q (.reg .r11) .cl, 3⟩,
   ⟨.shift .shl .q (.reg .r11) .cl, 3⟩,
   ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩,
   ⟨.setcc .ae (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩,
   ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.bin .test .q (.reg .rax) (.imm (-25)), 6⟩,
   ⟨.setcc .ne (.reg .rcx), 3⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩,
   ⟨.setcc .a (.reg .rax), 3⟩,
   ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩,
   ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩,
   ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.cmov .b .q .rax (.reg .r11), 4⟩,
   ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩,
   ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩,
   ⟨.cmov .be .q .rax (.reg .r11), 4⟩,
   ⟨.lea .q .r10 { base := some .r11, index := some .r9 }, 4⟩,
   ⟨.bin .sub .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .r11) (.reg .rsi), 3⟩,
   ⟨.cmov .ae .q .r10 (.reg .rax), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.shift .shr .q (.reg .r9) (.imm8 1), 3⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩,
   ⟨.cmov .be .q .rax (.reg .r10), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩,
   ⟨.setcc .ae (.reg .rdx), 3⟩,
   ⟨.bin .or .b (.reg .rdi) (.reg .rdx), 3⟩,
   ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩,
   ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩,
   ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩,
   ⟨.bin .test .b (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩,
   ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩,
   ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩,
   ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩,
   ⟨.cmov .ne .q .rax (.reg .rsi), 4⟩,
   ⟨.mov .q (.mem { base := some .r8 }) (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdi), 2⟩,
   ⟨.ret, 1⟩]

theorem decodedImage : sites.map (fun off => decodeInstruction (byteImage.drop off)) =
    ops.map some := by decide +kernel

theorem offsetsCoverImage :
    (ops.map Instr.len).scanl Nat.add 0 = sites ++ [byteImage.length] := by decide +kernel

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

private def RegisterFrame (s t : Cpu) (len : Nat) : Prop :=
  t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
  t.regs.rsp = s.regs.rsp ∧ t.regs.r8 = s.regs.r8 ∧
  nonvolatile t = nonvolatile s ∧ ambient t = ambient s

private theorem shiftPreservesDirection (k : ShiftKind) (sz : Size) (a result : Val) (n : Nat)
    (cf ofl af : Bool) (f : Flags) : (Flags.shiftFlags k sz a result n cf ofl af f).df = f.df := rfl

local macro "solve_register_frame" : tactic => `(tactic|
  (simp [RegisterFrame, observe, step, Cpu.stopped, *, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
    Op.lockIllegal, wellFormed2, Operand.isMem, Flags.logic, shiftPreservesDirection, Flags.add,
    Flags.sub, Flags.fromResult, ambient, nonvolatile]
   <;> split <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit, Regs.set,
       ambient, nonvolatile, shiftPreservesDirection, Flags.fromResult, *]))

private theorem registerBody (s : Cpu) (live : s.ms = none) (i : Nat)
    (lower : 4 ≤ i) (upper : i < 52) :
    let op := ops[i]!
    RegisterFrame s (step op s) op.len ∧ observe op s = (s.rip, none, none) := by
  have alternatives : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i
  · change RegisterFrame s (step ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ s) 4 ∧
        observe ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .q (.reg .rsi) (.imm 4611686018427387904), 10⟩ s) 10 ∧
        observe ⟨.mov .q (.reg .rsi) (.imm 4611686018427387904), 10⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .d (.reg .r9) (.imm 1), 6⟩ s) 6 ∧
        observe ⟨.mov .d (.reg .r9) (.imm 1), 6⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.shift .shl .q (.reg .r9) .cl, 3⟩ s) 3 ∧
        observe ⟨.shift .shl .q (.reg .r9) .cl, 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩ s) 3 ∧
        observe ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.shift .shr .q (.reg .r11) .cl, 3⟩ s) 3 ∧
        observe ⟨.shift .shr .q (.reg .r11) .cl, 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.shift .shl .q (.reg .r11) .cl, 3⟩ s) 3 ∧
        observe ⟨.shift .shl .q (.reg .r11) .cl, 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩ s) 3 ∧
        observe ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) 2 ∧
        observe ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.setcc .ae (.reg .rax), 3⟩ s) 3 ∧
        observe ⟨.setcc .ae (.reg .rax), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩ s) 2 ∧
        observe ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩ s) 4 ∧
        observe ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s) 2 ∧
        observe ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .test .q (.reg .rax) (.imm (-25)), 6⟩ s) 6 ∧
        observe ⟨.bin .test .q (.reg .rax) (.imm (-25)), 6⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.setcc .ne (.reg .rcx), 3⟩ s) 3 ∧
        observe ⟨.setcc .ne (.reg .rcx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.setcc .a (.reg .rax), 3⟩ s) 3 ∧
        observe ⟨.setcc .a (.reg .rax), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩ s) 2 ∧
        observe ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s) 3 ∧
        observe ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩ s) 3 ∧
        observe ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ s) 3 ∧
        observe ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩ s) 3 ∧
        observe ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .b .q .rax (.reg .r11), 4⟩ s) 4 ∧
        observe ⟨.cmov .b .q .rax (.reg .r11), 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩ s) 3 ∧
        observe ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .be .q .rax (.reg .r11), 4⟩ s) 4 ∧
        observe ⟨.cmov .be .q .rax (.reg .r11), 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.lea .q .r10 { base := some .r11, index := some .r9 }, 4⟩ s) 4 ∧
        observe ⟨.lea .q .r10 { base := some .r11, index := some .r9 }, 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .sub .q (.reg .rsi) (.reg .r9), 3⟩ s) 3 ∧
        observe ⟨.bin .sub .q (.reg .rsi) (.reg .r9), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .r11) (.reg .rsi), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .r11) (.reg .rsi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .ae .q .r10 (.reg .rax), 4⟩ s) 4 ∧
        observe ⟨.cmov .ae .q .r10 (.reg .rax), 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩ s) 3 ∧
        observe ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.shift .shr .q (.reg .r9) (.imm8 1), 3⟩ s) 3 ∧
        observe ⟨.shift .shr .q (.reg .r9) (.imm8 1), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩ s) 3 ∧
        observe ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .be .q .rax (.reg .r10), 4⟩ s) 4 ∧
        observe ⟨.cmov .be .q .rax (.reg .r10), 4⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ s) 3 ∧
        observe ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.setcc .ae (.reg .rdx), 3⟩ s) 3 ∧
        observe ⟨.setcc .ae (.reg .rdx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .or .b (.reg .rdi) (.reg .rdx), 3⟩ s) 3 ∧
        observe ⟨.bin .or .b (.reg .rdi) (.reg .rdx), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ s) 5 ∧
        observe ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩ s) 5 ∧
        observe ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩ s) 3 ∧
        observe ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .test .b (.reg .rcx) (.reg .rcx), 2⟩ s) 2 ∧
        observe ⟨.bin .test .b (.reg .rcx) (.reg .rcx), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩ s) 5 ∧
        observe ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩ s) 3 ∧
        observe ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s) 2 ∧
        observe ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩ s) 2 ∧
        observe ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩ s = (s.rip, none, none)
    solve_register_frame
  · change RegisterFrame s (step ⟨.cmov .ne .q .rax (.reg .rsi), 4⟩ s) 4 ∧
        observe ⟨.cmov .ne .q .rax (.reg .rsi), 4⟩ s = (s.rip, none, none)
    solve_register_frame

private def pcAt (base : Val) (i : Nat) := base + BitVec.ofNat 64 (sites[i]!)

private theorem atInstruction (i : Fin 55) :
    (decodeInstruction (byteImage.drop (sites[i.val]!))) = some (ops[i.val]!) := by
  decide +revert +kernel

private theorem nextLocation (i : Fin 54) :
    sites[i.val + 1]! = sites[i.val]! + (ops[i.val]!).len := by
  decide +revert +kernel

private theorem offsetBound (i : Fin 55) : (sites[i.val]!) < 2^64 := by
  decide +revert +kernel

private theorem fetchedAt (base : Val) (s : Cpu) (i : Fin 55)
    (mem : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base i.val) :
    fetch base s = some (ops[i.val]!) := by
  have cancel : pcAt base i.val - base = BitVec.ofNat 64 (sites[i.val]!) := by
    unfold pcAt
    bv_omega
  unfold fetch
  rw [mem, ip, cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (offsetBound i)]
  exact atInstruction i

private theorem fetchedJoin {base : Val} {s t u : Cpu} {a b : List Event}
    (h : Fetched base s a t) (h' : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private def coreTrace (base : Val) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => (pcAt base i, none, none) :: coreTrace base (i + 1) n

private def coreRun (s : Cpu) (i : Nat) : Nat → Cpu
  | 0 => s
  | n + 1 => coreRun (step (ops[i]!) s) (i + 1) n

private theorem fetchedCore (base : Val) (s : Cpu) (i n : Nat) (lb : 4 ≤ i) (ub : i + n ≤ 52)
    (mem : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base i) (live : s.ms = none) :
    let t := coreRun s i n
    Fetched base s (coreTrace base i n) t ∧ t.rip = pcAt base (i + n) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r8 = s.regs.r8 ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  induction n generalizing s i with
  | zero => exact ⟨.done _, ip, rfl, live, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let t := step (ops[i]!) s
    obtain ⟨⟨stable, running, pc, stack, output, register, env⟩, event⟩ :=
      registerBody s live i lb (by omega)
    have nip : t.rip = pcAt base (i + 1) := by
      rw [pc, ip]
      dsimp [pcAt]
      rw [nextLocation ⟨i, by omega⟩, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨rest, finish, restMem, restLive, restStack, restOut, restRegs, restEnv⟩ :=
      ih t (i + 1) (by omega) (by omega) (stable ▸ mem) nip running
    have exec := Fetched.next live (fetchedAt base s ⟨i, by omega⟩ mem ip) rest
    refine ⟨?_, ?_, restMem.trans stable, restLive, restStack.trans stack,
      restOut.trans output, restRegs.trans register, restEnv.trans env⟩
    · simpa only [coreTrace, coreRun, event, ip] using exec
    · change (coreRun t (i + 1) n).rip = _
      rw [finish]
      congr 1 <;> omega

private def regWord (s : Cpu) (r : GPR) (v : Val) (pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private def beforeBody (base : Val) (s : Cpu) : Cpu :=
  let a := regWord s .r8 (argument s 3) (pcAt base 1)
  let b := regWord a .rdi (readArgument s 0) (pcAt base 2)
  let c := regWord b .rcx (readArgument s 1) (pcAt base 3)
  regWord c .rdx (readArgument s 2) (pcAt base 4)

private theorem replayOne (base : Val) (s t : Cpu) (i : Fin 55)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base i.val)
    (live : s.ms = none) (event : Event)
    (obs : observe (ops[i.val]!) s = event) (exec : step (ops[i.val]!) s = t) :
    Fetched base s [event] t := by
  rw [← obs, ← exec]
  exact .next live (fetchedAt base s i image ip) (.done _)

private theorem fetchedPrefix (base : Val) (s : Cpu)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base) (live : s.ms = none) :
    Fetched base s [(base, none, none),
      (base + 3, some (argument s 0, 8), none),
      (base + 6, some (argument s 1, 8), none),
      (base + 9, some (argument s 2, 8), none)] (beforeBody base s) := by
  let a := regWord s .r8 (argument s 3) (pcAt base 1)
  let b := regWord a .rdi (readArgument s 0) (pcAt base 2)
  let c := regWord b .rcx (readArgument s 1) (pcAt base 3)
  let t := beforeBody base s
  have allOnes (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have q0 : Fetched base s [(base, none, none)] a := by
    apply replayOne base s a ⟨0, by decide⟩ image (by simpa [pcAt, sites] using ip) live
    · change (s.rip, none, none) = _
      rw [ip]
    · change step ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩ s = _
      simp [a, regWord, argument, pcAt, sites, ip, step, Cpu.stopped, live, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Op.lockIllegal,
        wellFormed2, Operand.isMem, Value.trunc, Value.zext, Value.writeView, Size.mask, allOnes]
  have q1 : Fetched base a [(base + 3, some (argument s 0, 8), none)] b := by
    apply replayOne base a b ⟨1, by decide⟩ image rfl live
    · change observe ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ a = _
      simp [observe, a, argument, regWord, pcAt, sites, Ea.addr, Ea.offset, Regs.get, Regs.set, Size.bytes]
    · change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ a = _
      simp [a, b, regWord, argument, readArgument, pcAt, sites, step, Cpu.stopped, live, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
        Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Value.trunc, Value.zext,
        Value.writeView, Size.mask, allOnes, BitVec.add_assoc]
  have q2 : Fetched base b [(base + 6, some (argument s 1, 8), none)] c := by
    apply replayOne base b c ⟨2, by decide⟩ image rfl live
    · change observe ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ b = _
      simp [observe, a, b, argument, regWord, pcAt, sites, Ea.addr, Ea.offset, Regs.get, Regs.set, Size.bytes]
    · change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ b = _
      simp [a, b, c, regWord, argument, readArgument, pcAt, sites, step, Cpu.stopped, live, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
        Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Value.trunc, Value.zext,
        Value.writeView, Size.mask, allOnes, BitVec.add_assoc]
  have q3 : Fetched base c [(base + 9, some (argument s 2, 8), none)] t := by
    apply replayOne base c t ⟨3, by decide⟩ image rfl live
    · change observe ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩ c = _
      simp [observe, a, b, c, argument, regWord, pcAt, sites, Ea.addr, Ea.offset, Regs.get, Regs.set, Size.bytes]
    · change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩ c = _
      simp [a, b, c, t, beforeBody, regWord, argument, readArgument, pcAt, sites, step, Cpu.stopped, live,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
        Regs.set, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Value.trunc, Value.zext,
        Value.writeView, Size.mask, allOnes, BitVec.add_assoc]
  exact fetchedJoin q0 (fetchedJoin q1 (fetchedJoin q2 q3))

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

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
private theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
private theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

private theorem stableImage (base p value : Val) (m : Mem) (image : memoryImage base m = byteImage)
    (apart : separated base byteImage.length p 8) : memoryImage base (m.writeSize .q p value) = byteImage := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i j bound hj))

private theorem fetchedSuffix (base : Val) (s : Cpu)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base 52) (live : s.ms = none)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (code : separated base byteImage.length s.regs.r8 8)
    (stack : separated s.regs.rsp 8 s.regs.r8 8) :
    ∃ t, Fetched base s [(pcAt base 52, none, some (s.regs.r8, 8)),
      (pcAt base 53, none, none), (pcAt base 54, some (s.regs.rsp, 8), none)] t ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.mem = s.mem.writeSize .q s.regs.r8 s.regs.rax ∧ t.regs.rax = Value.trunc .d s.regs.rdi ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let a := step (ops[52]!) s
  let b := step (ops[53]!) a
  let t := step (ops[54]!) b
  have allOnes (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have effectsA : a = { s with
      mem := s.mem.writeSize .q s.regs.r8 s.regs.rax
      rip := pcAt base 53 } := by
    simp [a, ops, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
      Cpu.writeMem, Cpu.getReg, Cpu.setRip, Regs.get, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, allOnes, ip, pcAt, sites, BitVec.add_assoc]
  have effectsB : b = { a with
      regs := { a.regs with rax := Value.trunc .d a.regs.rdi }
      rip := pcAt base 54 } := by
    simp [b, ops, step, Cpu.stopped, effectsA, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Op.lockIllegal, wellFormed2, Operand.isMem,
      Value.trunc, Value.zext, Value.writeView, Size.mask, pcAt, sites, BitVec.add_assoc, BitVec.and_assoc]
  have returnPreserved : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [effectsB, effectsA]
    exact output_preserves_return _ _ _ _ stack
  have normal : b.ms = none := by simpa [effectsB, effectsA] using live
  have effectsT : t = { b with
      regs := { b.regs with rsp := b.regs.rsp + 8 }
      rip := b.mem.readSize .q b.regs.rsp } := by
    have allowed : canonical (b.mem.readSize .q b.regs.rsp) = true := returnPreserved ▸ canonicalReturn
    simp [t, ops, step, Cpu.stopped, normal, allowed, Cpu.readMem, Regs.get, Cpu.setReg,
      Regs.set, Value.writeView, Value.zext, Value.trunc, Size.mask, allOnes]
  have q0 := fetchedAt base s ⟨52, by decide⟩ image ip
  have q1 := fetchedAt base a ⟨53, by decide⟩
    (by rw [effectsA]; exact stableImage base _ _ _ image code) (by simp [effectsA])
  have q2 := fetchedAt base b ⟨54, by decide⟩
    (by rw [effectsB, effectsA]; exact stableImage base _ _ _ image code) (by simp [effectsB])
  have haltedA : a.ms = none := by simpa [effectsA] using live
  have fetched := Fetched.next live q0 (Fetched.next haltedA q1 (Fetched.next normal q2 (Fetched.done t)))
  have q0obs : observe (ops[52]!) s = (pcAt base 52, none, some (s.regs.r8, 8)) := by
    simp [observe, ops, ip, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  have q1obs : observe (ops[53]!) a = (pcAt base 53, none, none) := by simp [observe, ops, effectsA]
  have q2obs : observe (ops[54]!) b = (pcAt base 54, some (s.regs.rsp, 8), none) := by
    simp [observe, ops, effectsB, effectsA]
  refine ⟨t, ?_, ?_⟩
  · change Fetched base s [observe (ops[52]!) s, observe (ops[53]!) a, observe (ops[54]!) b] t at fetched
    rwa [q0obs, q1obs, q2obs] at fetched
  · rw [effectsT]
    change b.mem.readSize .q b.regs.rsp = _ ∧ _
    rw [returnPreserved]
    simp [effectsB, effectsA, live, nonvolatile, ambient]

/-- All 55 instructions follow the same fetched path for every legal entry,
including each of the 3 loads, fixed store and stack access on return. -/
theorem fetchedFixedTrace (base : Val) (s : Cpu) (r w x : Val → Prop) (e : Entry base s r w x) :
    ∃ t, Fetched base s (fixedTrace base s) t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let initial := beforeBody base s
  let body := coreRun initial 4 48
  have opened := fetchedPrefix base s e.image e.ip e.running
  obtain ⟨middle, pc, mem, live, stack, out, nonvol, env⟩ :=
    fetchedCore base initial 4 48 (by decide) (by decide) e.image rfl e.running
  have bodyCanReturn : canonical (body.mem.readSize .q body.regs.rsp) = true := by
    change canonical ((coreRun initial 4 48).mem.readSize .q (coreRun initial 4 48).regs.rsp) = true
    rw [mem, stack]
    exact e.canonicalReturn
  have stackFrame : separated body.regs.rsp 8 body.regs.r8 8 := by
    change separated (coreRun initial 4 48).regs.rsp 8 (coreRun initial 4 48).regs.r8 8
    rw [stack, out]
    exact e.outputStack
  have codeFrame : separated base byteImage.length body.regs.r8 8 := by
    change separated base byteImage.length (coreRun initial 4 48).regs.r8 8
    rw [out]
    exact e.outputCode
  obtain ⟨t, suffix, tpc, tsp, _, _, tms, treg, tenv⟩ :=
    fetchedSuffix base body (mem ▸ e.image) pc live bodyCanReturn codeFrame stackFrame
  have outPtr : body.regs.r8 = argument s 3 := out
  have stackPtr : body.regs.rsp = s.regs.rsp := stack
  have memory : body.mem = s.mem := mem
  rw [outPtr, stackPtr] at suffix
  rw [memory, stackPtr] at tpc
  rw [stackPtr] at tsp
  have traceEq : fixedTrace base s = [(base, none, none),
      (base + 3, some (argument s 0, 8), none), (base + 6, some (argument s 1, 8), none),
      (base + 9, some (argument s 2, 8), none)] ++ (coreTrace base 4 48 ++
      [(pcAt base 52, none, some (argument s 3, 8)), (pcAt base 53, none, none),
        (pcAt base 54, some (s.regs.rsp, 8), none)]) := by
    change (base + 0#64, none, none) :: _ = _
    simp only [BitVec.add_zero]
    rfl
  exact ⟨t, traceEq.symm ▸ fetchedJoin opened (fetchedJoin middle suffix), tpc, tsp, tms,
    treg.trans nonvol, tenv.trans env⟩

theorem confidentialTrace (base : Val) (s t : Cpu) (r w x : Val → Prop)
    (es : Entry base s r w x) (et : Entry base t r w x) (h : SamePublicInputs s t) :
    ∃ s' t' trace, Fetched base s trace s' ∧ Fetched base t trace t' ∧
      s'.rip = s.mem.readSize .q s.regs.rsp ∧ t'.rip = t.mem.readSize .q t.regs.rsp ∧
      s'.ms = none ∧ t'.ms = none := by
  obtain ⟨s', sr, spc, _, sm, _, _⟩ := fetchedFixedTrace base s r w x es
  obtain ⟨t', tr, tpc, _, tm, _, _⟩ := fetchedFixedTrace base t r w x et
  have traceEq : fixedTrace base s = fixedTrace base t := by
    unfold fixedTrace
    apply List.map_congr_left
    intro i _
    by_cases h3 : i = 3
    · subst i
      simp [h.1 0]
    by_cases h6 : i = 6
    · subst i
      simp [h.1 1]
    by_cases h9 : i = 9
    · subst i
      simp [h.1 2]
    by_cases hret : i = 181
    · subst i
      simp [h.2.1]
    split <;> simp_all [h.1 3]
  exact ⟨s', t', fixedTrace base s, sr, traceEq.symm ▸ tr, spc, tpc, sm, tm⟩

end Quic.PNDecode.X86_64Fixed
