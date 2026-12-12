import Proofs.QuicAppPendingX86_64Run
import Proofs.QuicAppPendingX86_64Fetch
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.X86_64

open X86 Quic.Baseline
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS Entry Executes registered key observe)
open Quic.Put24.Contract (Load)
open Quic.AppPending.Baseline (datum publicReads)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Only register and flag values that may reach an observation are related. -/
def SameRegisters (i : Nat) (s t : Cpu) : Prop :=
  (i ∈ [184, 186, 192, 208, 250] → s.flags.cf = t.flags.cf) ∧
  (i ∈ [121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256] → s.regs.r10 = t.regs.r10) ∧
  (i ∈ [180, 184, 186, 188, 246] → s.regs.r11 = t.regs.r11) ∧
  (i ∈ [86, 90, 96, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260] → s.regs.r8 = t.regs.r8) ∧
  (i ∈ [103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 223, 230, 232, 240, 242, 246] → s.regs.r9 = t.regs.r9) ∧
  (i ∈ [32, 35, 201] → s.regs.rax = t.regs.rax) ∧
  (i ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 276] → s.regs.rcx = t.regs.rcx) ∧
  (i ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260] → s.regs.rdi = t.regs.rdi) ∧
  (i ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260] → s.regs.rdx = t.regs.rdx) ∧
  (i ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260] → s.regs.rsi = t.regs.rsi) ∧
  (i ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285] → s.regs.rsp = t.regs.rsp) ∧
  (i ∈ [12, 19, 38, 52, 66, 90, 115, 128, 137, 146, 155, 164, 174, 184, 186, 219, 230, 240, 260] → s.flags.zf = t.flags.zf)

private theorem sameSetRip (i : Nat) (s t : Cpu) (l r : Val) :
    SameRegisters i (s.setRip l) (t.setRip r) = SameRegisters i s t := rfl

def PairLocation (base stop : Val) (s t : Cpu) : Prop :=
  (s.rip = stop ∧ t.rip = stop) ∨
  ∃ i ∈ sites, s.rip = address base i ∧ t.rip = address base i ∧ SameRegisters i s t

def PairCheck (i : Nat) : Prop :=
  ∀ (base stop : Val) s t inst,
    decode (image.drop i) = some inst → s.rip = address base i → t.rip = address base i →
    SameRegisters i s t → s.ms = none → t.ms = none →
    (s.mem.readSize .q s.regs.rsp = stop) → (t.mem.readSize .q t.regs.rsp = stop) →
    (∀ a, (observe inst s).read = some a → datum s.mem.read a = datum t.mem.read a) →
    (∀ j ∈ sites, canonical (address base j) = true) → canonical stop = true →
    observe inst s = observe inst t ∧ PairLocation base stop (step inst s) (step inst t)

private theorem maskWord (a : Val) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem addZeroWord (a : Val) : a + (0 : Val) = a := BitVec.add_zero a

set_option hygiene false in
local macro "pair_at" n:num op:term : tactic => `(tactic| (
  intro base stop s t inst decoded pcS pcT keep liveS liveT retS retT mem code retCan
  have known : decode (image.drop $n) = some $op := by decide +kernel
  have eq := Option.some.inj (decoded.symm.trans known)
  subst inst
  clear decoded known
  have pcs := pcS.trans pcT.symm
  simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil, and_true,
    true_and, true_implies, false_implies, false_or, or_false, and_false, false_and] at keep))

set_option hygiene false in
local macro "pair_to" n:num : tactic => `(tactic| (
  refine .inr ⟨$n, by decide, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Oracle.draw,
      pcS, address, BitVec.add_assoc]
    apply congrArg (fun offset : Val => base + offset)
    decide
  · simp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Oracle.draw,
      pcT, address, BitVec.add_assoc]
    apply congrArg (fun offset : Val => base + offset)
    decide
  · try rw [sameSetRip]
    simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil, and_true,
      true_and, true_implies, false_implies, false_or, or_false, and_false, false_and]
    simp (config := {failIfUnchanged := false}) only [Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc,
      Size.mask, BitVec.and_allOnes, maskWord, addZeroWord, Flags.logic, Flags.fromResult,
      Flags.sub, Flags.add, Value.isZero, Flags.addResult, Flags.subResult, Flags.mulFlags,
      reduceCtorEq, if_false, if_true] at keep ⊢
    first | exact keep | grind only))

set_option hygiene false in
local macro "pair_exec" : tactic => `(tactic| (
  simp (config := {failIfUnchanged := false}) only [step, Cpu.stopped, liveS, liveT, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem,
    Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false, if_true,
    BitVec.zero_add, BitVec.add_zero, addZeroWord, imulrEncodable]))

set_option hygiene false in
local macro "pair_simple" n:num op:term "=>" next:num : tactic => `(tactic| (
  pair_at $n $op
  refine ⟨by simp [observe, pcs], ?_⟩
  pair_exec
  pair_to $next))

set_option hygiene false in
local macro "pair_read" n:num op:term "usesReg" reg:ident "atByte" off:num "readWidth" size:num "=>" next:num : tactic => `(tactic| (
  pair_at $n $op
  have regEq : s.regs.get .$reg = t.regs.get .$reg := by
    simp only [Regs.get]
    grind only
  have regSame := regEq
  simp only [Regs.get] at regSame
  have seen : (observe $op s).read = some (s.regs.get .$reg + BitVec.ofNat 64 $off, $size) := by
    simp [observe, Ea.addr, Ea.offset, Regs.get, addZeroWord]
  have event : observe $op s = observe $op t := by
    simp [observe, Ea.addr, Ea.offset, Regs.get, addZeroWord, pcs, regSame]
  have input := mem _ seen
  have eq : (if $size = 1 then s.mem.readSize .b (s.regs.get .$reg + BitVec.ofNat 64 $off)
      else s.mem.readSize .q (s.regs.get .$reg + BitVec.ofNat 64 $off)) =
      (if $size = 1 then t.mem.readSize .b (t.regs.get .$reg + BitVec.ofNat 64 $off)
      else t.mem.readSize .q (t.regs.get .$reg + BitVec.ofNat 64 $off)) := by
    rw [← regEq]
    first
    | simpa (config := {decide := true}) only [datum, Prod.fst, Prod.snd, read64_bytes, if_false] using input
    | simpa (config := {decide := true}) [datum, Mem.readSize, Mem.readN] using input
  simp (config := {decide := true}) only [Regs.get, addZeroWord, if_true, if_false] at eq
  refine ⟨event, ?_⟩
  pair_exec
  pair_to $next))

set_option hygiene false in
local macro "pair_branch" n:num condition:term "pairedDelta" delta:term "pairedLen" len:num "=>" target:num fall:num : tactic => `(tactic| (
  pair_at $n (⟨.jcc $condition $delta, $len⟩)
  refine ⟨by simp [observe, pcs], ?_⟩
  have jumpS : s.rip + BitVec.ofNat 64 $len + $delta = address base $target := by
    simp only [pcS, address, BitVec.add_assoc]
    apply congrArg (fun x : Val => base + x)
    decide
  have jumpT := pcs ▸ jumpS
  rw [branch_effect s liveS $condition $delta $len (jumpS.symm ▸ code $target (by decide)),
    branch_effect t liveT $condition $delta $len (jumpT.symm ▸ code $target (by decide))]
  have equal : Cc.eval $condition s.flags = Cc.eval $condition t.flags := by
    simp only [Cc.eval]
    grind only
  rw [equal]
  split
  · pair_to $target
  · pair_to $fall))

set_option hygiene false in
local macro "pair_return" n:num : tactic => `(tactic| (
  pair_at $n (⟨.ret, 1⟩)
  have sp : s.regs.rsp = t.regs.rsp := by grind only
  refine ⟨by simp [observe, pcs, sp], .inl ?_⟩
  simp [step, Cpu.stopped, liveS, liveT, Op.lockIllegal, Cpu.readMem, Regs.get,
    retS, retT, retCan]))

set_option hygiene false in
local macro "pair_store" n:num op:term "=>" next:num : tactic => `(tactic| (
  pair_at $n $op
  have out : s.regs.rcx = t.regs.rcx := by grind only
  refine ⟨by simp [observe, Ea.addr, Ea.offset, Regs.get, pcs, out], ?_⟩
  pair_exec
  pair_to $next))

set_option hygiene false in
local macro "pair_jump" n:num delta:term "pairedLen" len:num "=>" target:num : tactic => `(tactic| (
  pair_at $n (⟨.jmp (.rel $delta), $len⟩)
  refine ⟨by simp [observe, pcs], ?_⟩
  have jumpS : s.rip + BitVec.ofNat 64 $len + $delta = address base $target := by
    simp only [pcS, address, BitVec.add_assoc]
    apply congrArg (fun x : Val => base + x)
    decide
  have jumpT := pcs ▸ jumpS
  have validS := jumpS.symm ▸ code $target (by decide)
  have validT := jumpT.symm ▸ code $target (by decide)
  pair_exec
  simp only [validS, validT, if_true]
  pair_to $target))

private theorem pair0 : PairCheck 0 := by
  pair_read 0 (⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩) usesReg rsi atByte 0 readWidth 8 => 3

private theorem pair3 : PairCheck 3 := by
  pair_simple 3 (⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩) => 6

private theorem pair6 : PairCheck 6 := by
  pair_read 6 (⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩) usesReg rdx atByte 0 readWidth 8 => 9

private theorem pair9 : PairCheck 9 := by
  pair_simple 9 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) => 12

private theorem pair12 : PairCheck 12 := by
  pair_branch 12 .e pairedDelta 30 pairedLen 2 => 44 14

private theorem pair14 : PairCheck 14 := by
  pair_read 14 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 2), 5⟩) usesReg rsi atByte 8 readWidth 8 => 19

private theorem pair19 : PairCheck 19 := by
  pair_branch 19 .ne pairedDelta 251 pairedLen 6 => 276 25

private theorem pair25 : PairCheck 25 := by
  pair_read 25 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 1336 }), 7⟩) usesReg rsi atByte 1336 readWidth 8 => 32

private theorem pair32 : PairCheck 32 := by
  pair_simple 32 (⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩) => 35

private theorem pair35 : PairCheck 35 := by
  pair_simple 35 (⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩) => 38

private theorem pair38 : PairCheck 38 := by
  pair_branch 38 .ne pairedDelta 232 pairedLen 6 => 276 44

private theorem pair44 : PairCheck 44 := by
  pair_read 44 (⟨.bin .test .q (.mem { base := some .rsi, disp := 72 }) (.imm 25024), 8⟩) usesReg rsi atByte 72 readWidth 8 => 52

private theorem pair52 : PairCheck 52 := by
  pair_branch 52 .ne pairedDelta 208 pairedLen 6 => 266 58

private theorem pair58 : PairCheck 58 := by
  pair_read 58 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 224 }) (.imm (-1)), 8⟩) usesReg rsi atByte 224 readWidth 8 => 66

private theorem pair66 : PairCheck 66 := by
  pair_branch 66 .ne pairedDelta 194 pairedLen 6 => 266 72

private theorem pair72 : PairCheck 72 := by
  pair_read 72 (⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩) usesReg rdi atByte 928 readWidth 8 => 79

private theorem pair79 : PairCheck 79 := by
  pair_read 79 (⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2184 }), 7⟩) usesReg rsi atByte 2184 readWidth 8 => 86

private theorem pair86 : PairCheck 86 := by
  pair_simple 86 (⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩) => 90

private theorem pair90 : PairCheck 90 := by
  pair_branch 90 .e pairedDelta 180 pairedLen 6 => 276 96

private theorem pair96 : PairCheck 96 := by
  pair_simple 96 (⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩) => 103

private theorem pair103 : PairCheck 103 := by
  pair_simple 103 (⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩) => 106

private theorem pair106 : PairCheck 106 := by
  pair_read 106 (⟨.mov .q (.reg .r8) (.mem { base := some .r9, disp := 24 }), 4⟩) usesReg r9 atByte 24 readWidth 8 => 110

private theorem pair110 : PairCheck 110 := by
  pair_read 110 (⟨.bin .cmp .q (.mem { base := some .r9, disp := 32 }) (.imm (-1)), 5⟩) usesReg r9 atByte 32 readWidth 8 => 115

private theorem pair115 : PairCheck 115 := by
  pair_branch 115 .e pairedDelta (-31) pairedLen 2 => 86 117

private theorem pair117 : PairCheck 117 := by
  pair_read 117 (⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 48 }), 4⟩) usesReg r9 atByte 48 readWidth 8 => 121

private theorem pair121 : PairCheck 121 := by
  pair_simple 121 (⟨.bin .test .d (.reg .r10) (.imm 1536), 7⟩) => 128

private theorem pair128 : PairCheck 128 := by
  pair_branch 128 .ne pairedDelta 132 pairedLen 6 => 266 134

private theorem pair134 : PairCheck 134 := by
  pair_simple 134 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) => 137

private theorem pair137 : PairCheck 137 := by
  pair_branch 137 .e pairedDelta 84 pairedLen 2 => 223 139

private theorem pair139 : PairCheck 139 := by
  pair_simple 139 (⟨.bin .test .d (.reg .r10) (.imm 4096), 7⟩) => 146

private theorem pair146 : PairCheck 146 := by
  pair_branch 146 .e pairedDelta 9 pairedLen 2 => 157 148

private theorem pair148 : PairCheck 148 := by
  pair_simple 148 (⟨.bin .test .d (.reg .r10) (.imm 256), 7⟩) => 155

private theorem pair155 : PairCheck 155 := by
  pair_branch 155 .e pairedDelta 109 pairedLen 2 => 266 157

private theorem pair157 : PairCheck 157 := by
  pair_simple 157 (⟨.bin .test .d (.reg .r10) (.imm 2048), 7⟩) => 164

private theorem pair164 : PairCheck 164 := by
  pair_branch 164 .ne pairedDelta (-80) pairedLen 2 => 86 166

private theorem pair166 : PairCheck 166 := by
  pair_read 166 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) usesReg r9 atByte 128 readWidth 1 => 174

private theorem pair174 : PairCheck 174 := by
  pair_branch 174 .ne pairedDelta 90 pairedLen 2 => 266 176

private theorem pair176 : PairCheck 176 := by
  pair_read 176 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) usesReg r9 atByte 104 readWidth 8 => 180

private theorem pair180 : PairCheck 180 := by
  pair_read 180 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) usesReg r9 atByte 96 readWidth 8 => 184

private theorem pair184 : PairCheck 184 := by
  pair_branch 184 .e pairedDelta 26 pairedLen 2 => 212 186

private theorem pair186 : PairCheck 186 := by
  pair_branch 186 .a pairedDelta (-102) pairedLen 2 => 86 188

private theorem pair188 : PairCheck 188 := by
  pair_read 188 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 120 }), 4⟩) usesReg r9 atByte 120 readWidth 8 => 192

private theorem pair192 : PairCheck 192 := by
  pair_branch 192 .ae pairedDelta (-108) pairedLen 2 => 86 194

private theorem pair194 : PairCheck 194 := by
  pair_read 194 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 2120 }), 7⟩) usesReg rsi atByte 2120 readWidth 8 => 201

private theorem pair201 : PairCheck 201 := by
  pair_read 201 (⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2112 }), 7⟩) usesReg rsi atByte 2112 readWidth 8 => 208

private theorem pair208 : PairCheck 208 := by
  pair_branch 208 .b pairedDelta 56 pairedLen 2 => 266 210

private theorem pair210 : PairCheck 210 := by
  pair_jump 210 (-126) pairedLen 2 => 86

private theorem pair212 : PairCheck 212 := by
  pair_simple 212 (⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩) => 219

private theorem pair219 : PairCheck 219 := by
  pair_branch 219 .ne pairedDelta 45 pairedLen 2 => 266 221

private theorem pair221 : PairCheck 221 := by
  pair_jump 221 29 pairedLen 2 => 252

private theorem pair223 : PairCheck 223 := by
  pair_simple 223 (⟨.bin .test .d (.reg .r10) (.imm 4224), 7⟩) => 230

private theorem pair230 : PairCheck 230 := by
  pair_branch 230 .ne pairedDelta 34 pairedLen 2 => 266 232

private theorem pair232 : PairCheck 232 := by
  pair_read 232 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) usesReg r9 atByte 128 readWidth 1 => 240

private theorem pair240 : PairCheck 240 := by
  pair_branch 240 .ne pairedDelta 24 pairedLen 2 => 266 242

private theorem pair242 : PairCheck 242 := by
  pair_read 242 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) usesReg r9 atByte 104 readWidth 8 => 246

private theorem pair246 : PairCheck 246 := by
  pair_read 246 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) usesReg r9 atByte 96 readWidth 8 => 250

private theorem pair250 : PairCheck 250 := by
  pair_branch 250 .b pairedDelta 14 pairedLen 2 => 266 252

private theorem pair252 : PairCheck 252 := by
  pair_simple 252 (⟨.bin .and .d (.reg .r10) (.imm 48), 4⟩) => 256

private theorem pair256 : PairCheck 256 := by
  pair_simple 256 (⟨.bin .cmp .d (.reg .r10) (.imm 16), 4⟩) => 260

private theorem pair260 : PairCheck 260 := by
  pair_branch 260 .ne pairedDelta (-180) pairedLen 6 => 86 266

private theorem pair266 : PairCheck 266 := by
  pair_store 266 (⟨.mov .q (.mem { base := some .rcx }) (.imm 1), 7⟩) => 273

private theorem pair273 : PairCheck 273 := by
  pair_simple 273 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) => 275

private theorem pair275 : PairCheck 275 := by
  pair_return 275

private theorem pair276 : PairCheck 276 := by
  pair_store 276 (⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩) => 283

private theorem pair283 : PairCheck 283 := by
  pair_simple 283 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) => 285

private theorem pair285 : PairCheck 285 := by
  pair_return 285

private theorem pairPart0 (n : Nat) (atSite : n ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106]) : PairCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair0
  · exact pair3
  · exact pair6
  · exact pair9
  · exact pair12
  · exact pair14
  · exact pair19
  · exact pair25
  · exact pair32
  · exact pair35
  · exact pair38
  · exact pair44
  · exact pair52
  · exact pair58
  · exact pair66
  · exact pair72
  · exact pair79
  · exact pair86
  · exact pair90
  · exact pair96
  · exact pair103
  · exact pair106

private theorem pairPart1 (n : Nat) (atSite : n ∈ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194]) : PairCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair110
  · exact pair115
  · exact pair117
  · exact pair121
  · exact pair128
  · exact pair134
  · exact pair137
  · exact pair139
  · exact pair146
  · exact pair148
  · exact pair155
  · exact pair157
  · exact pair164
  · exact pair166
  · exact pair174
  · exact pair176
  · exact pair180
  · exact pair184
  · exact pair186
  · exact pair188
  · exact pair192
  · exact pair194

private theorem pairPart2 (n : Nat) (atSite : n ∈ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285]) : PairCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair201
  · exact pair208
  · exact pair210
  · exact pair212
  · exact pair219
  · exact pair221
  · exact pair223
  · exact pair230
  · exact pair232
  · exact pair240
  · exact pair242
  · exact pair246
  · exact pair250
  · exact pair252
  · exact pair256
  · exact pair260
  · exact pair266
  · exact pair273
  · exact pair275
  · exact pair276
  · exact pair283
  · exact pair285

theorem linkedPair {i : Nat} (inSites : i ∈ sites) : PairCheck i := by
  rw [show sites = [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106] ++ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194] ++ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285] by decide] at inSites
  simp only [List.mem_append] at inSites
  rcases inSites with (left | middle) | right
  · exact pairPart0 i left
  · exact pairPart1 i middle
  · exact pairPart2 i right


end Quic.AppPending.X86_64
