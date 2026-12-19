import Expected.QuicTPIntX86_64Path
import Expected.QuicHeapFreeX86
import Proofs.QuicVlenX86_64

namespace Quic.TPWrite.X86_64.Access

open X86
open Quic.TPInt.X86_64
open Quic.SetLossTimer.RFC9002 (Prefix)

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def context (s : Cpu) := (s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)
def Safe (i : Instr) := ∀ s, context (step i s) = context s

local macro "unchanged" : tactic =>
  `(tactic| (
    intro s
    simp only [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
      Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,
      Cpu.halt,Cpu.push,context]
    all_goals repeat' first | rfl | split))

private theorem safe0 : Safe ⟨.push .q (.reg .rbx), 1⟩ := by unchanged
private theorem safe1 : Safe ⟨.push .q (.reg .rbp), 1⟩ := by unchanged
private theorem safe2 : Safe ⟨.push .q (.reg .r12), 2⟩ := by unchanged
private theorem safe3 : Safe ⟨.push .q (.reg .r13), 2⟩ := by unchanged
private theorem safe4 : Safe ⟨.push .q (.reg .r14), 2⟩ := by unchanged
private theorem safe5 : Safe ⟨.push .q (.reg .r15), 2⟩ := by unchanged
private theorem safe6 : Safe ⟨.bin .sub .q (.reg .rsp) (.imm 0x68), 4⟩ := by unchanged
private theorem safe7 : Safe ⟨.mov .q (.reg .r13) (.mem { base := some .rdi }), 3⟩ := by unchanged
private theorem safe8 : Safe ⟨.mov .q (.reg .r12) (.mem { base := some .rsi }), 3⟩ := by unchanged
private theorem safe9 : Safe ⟨.mov .q (.reg .r14) (.mem { base := some .rdx }), 3⟩ := by unchanged
private theorem safe10 : Safe ⟨.mov .q (.reg .r15) (.reg .rcx), 3⟩ := by unchanged
private theorem safe11 : Safe ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩ := by unchanged
private theorem safe12 : Safe ⟨.lea .q .rsi { base := some .rsp, disp := 0x38 }, 5⟩ := by unchanged
private theorem safe13 : Safe ⟨.call (.rel (-21255)), 5⟩ := by unchanged
private theorem safe14 : Safe ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by unchanged
private theorem safe15 : Safe ⟨.lea .q .rdi { base := some .rsp, disp := 0x20 }, 5⟩ := by unchanged
private theorem safe16 : Safe ⟨.mov .q (.mem { base := some .rsp, disp := 0x40 }) (.reg .rsi), 5⟩ := by unchanged
private theorem safe17 : Safe ⟨.mov .q (.mem { base := some .rsp, disp := 0x48 }) (.imm 0x8), 9⟩ := by unchanged
private theorem safe18 : Safe ⟨.mov .q (.mem { base := some .rsp, disp := 0x60 }) (.reg .rdi), 5⟩ := by unchanged
private theorem safe19 : Safe ⟨.lea .q .rdi { base := some .rsp, disp := 0x40 }, 5⟩ := by unchanged
private theorem safe20 : Safe ⟨.lea .q .rsi { base := some .rsp, disp := 0x48 }, 5⟩ := by unchanged
private theorem safe21 : Safe ⟨.lea .q .rdx { base := some .rsp, disp := 0x50 }, 5⟩ := by unchanged
private theorem safe22 : Safe ⟨.call (.rel (-21238)), 5⟩ := by unchanged
private theorem safe23 : Safe ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := by unchanged
private theorem safe24 : Safe ⟨.jcc .e 2, 2⟩ := by unchanged
private theorem safe25 : Safe ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 0x60 }), 5⟩ := by unchanged
private theorem safe26 : Safe ⟨.lea .q .rsi { base := some .rsp, disp := 0x58 }, 5⟩ := by unchanged
private theorem safe27 : Safe ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 0x50 }), 5⟩ := by unchanged
private theorem safe28 : Safe ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by unchanged
private theorem safe29 : Safe ⟨.repstrop .rep .movs .b, 2⟩ := by unchanged
private theorem safe30 : Safe ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by unchanged
private theorem safe31 : Safe ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ := by unchanged
private theorem safe32 : Safe ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 0x38 }), 5⟩ := by unchanged
private theorem safe33 : Safe ⟨.call (.rel (-21314)), 5⟩ := by unchanged
private theorem safe34 : Safe ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ := by unchanged
private theorem safe35 : Safe ⟨.call (.rel (-21388)), 5⟩ := by unchanged
private theorem safe36 : Safe ⟨.lea .q .rsi { base := some .rsp, disp := 0x20 }, 5⟩ := by unchanged
private theorem safe37 : Safe ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ := by unchanged
private theorem safe38 : Safe ⟨.bin .sub .q (.reg .rdx) (.reg .rsi), 3⟩ := by unchanged
private theorem safe39 : Safe ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩ := by unchanged
private theorem safe40 : Safe ⟨.bin .cmp .q (.reg .r14) (.reg .rdx), 3⟩ := by unchanged
private theorem safe41 : Safe ⟨.jcc .b 17, 2⟩ := by unchanged
private theorem safe42 : Safe ⟨.mov .q (.mem { base := some .r15 }) (.reg .rdx), 3⟩ := by unchanged
private theorem safe43 : Safe ⟨.lea .q .rdi { base := some .r15, disp := 0x8 }, 4⟩ := by unchanged
private theorem safe44 : Safe ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by unchanged
private theorem safe45 : Safe ⟨.bin .add .q (.reg .rsp) (.imm 0x68), 4⟩ := by unchanged
private theorem safe46 : Safe ⟨.pop .q ((.reg .r15)), 2⟩ := by unchanged
private theorem safe47 : Safe ⟨.pop .q ((.reg .r14)), 2⟩ := by unchanged
private theorem safe48 : Safe ⟨.pop .q ((.reg .r13)), 2⟩ := by unchanged
private theorem safe49 : Safe ⟨.pop .q ((.reg .r12)), 2⟩ := by unchanged
private theorem safe50 : Safe ⟨.pop .q ((.reg .rbp)), 1⟩ := by unchanged
private theorem safe51 : Safe ⟨.pop .q ((.reg .rbx)), 1⟩ := by unchanged
private theorem safe52 : Safe ⟨.ret, 1⟩ := by unchanged
private theorem safe53 : Safe ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ := by unchanged
private theorem safe54 : Safe ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ := by unchanged
private theorem safe55 : Safe ⟨.bin .cmp .q (.reg .rdx) (.imm 64), 4⟩ := by unchanged
private theorem safe56 : Safe ⟨.jcc .b 33, 2⟩ := by unchanged
private theorem safe57 : Safe ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := by unchanged
private theorem safe58 : Safe ⟨.bin .cmp .q (.reg .rdx) (.imm 16384), 7⟩ := by unchanged
private theorem safe59 : Safe ⟨.jcc .b 19, 2⟩ := by unchanged
private theorem safe60 : Safe ⟨.mov .d (.reg .rax) (.imm 4), 5⟩ := by unchanged
private theorem safe61 : Safe ⟨.bin .cmp .q (.reg .rdx) (.imm 1073741824), 7⟩ := by unchanged
private theorem safe62 : Safe ⟨.jcc .b 5, 2⟩ := by unchanged
private theorem safe63 : Safe ⟨.mov .d (.reg .rax) (.imm 8), 5⟩ := by unchanged
private theorem safe64 : Safe ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ := by unchanged
private theorem safe65 : Safe ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ := by unchanged
private theorem safe66 : Safe ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ := by unchanged
private theorem safe67 : Safe ⟨.bin .cmp .q (.reg .rax) (.imm 64), 4⟩ := by unchanged
private theorem safe68 : Safe ⟨.jcc .b 58, 2⟩ := by unchanged
private theorem safe69 : Safe ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ := by unchanged
private theorem safe70 : Safe ⟨.bin .cmp .q (.reg .rax) (.imm 16384), 6⟩ := by unchanged
private theorem safe71 : Safe ⟨.jcc .b 40, 2⟩ := by unchanged
private theorem safe72 : Safe ⟨.mov .d (.reg .rcx) (.imm 4), 5⟩ := by unchanged
private theorem safe73 : Safe ⟨.bin .cmp .q (.reg .rax) (.imm 1073741824), 6⟩ := by unchanged
private theorem safe74 : Safe ⟨.jcc .b 20, 2⟩ := by unchanged
private theorem safe75 : Safe ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩ := by unchanged
private theorem safe76 : Safe ⟨.mov .q (.reg .r8) (.imm (-4611686018427387904)), 10⟩ := by unchanged
private theorem safe77 : Safe ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩ := by unchanged
private theorem safe78 : Safe ⟨.jmp (.rel 12), 2⟩ := by unchanged
private theorem safe79 : Safe ⟨.bin .or .d (.reg .rax) (.imm 2147483648), 5⟩ := by unchanged
private theorem safe80 : Safe ⟨.jmp (.rel 5), 2⟩ := by unchanged
private theorem safe81 : Safe ⟨.bin .or .d (.reg .rax) (.imm 16384), 5⟩ := by unchanged
private theorem safe82 : Safe ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ := by unchanged
private theorem safe83 : Safe ⟨.jcc .a 23, 2⟩ := by unchanged
private theorem safe84 : Safe ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ := by unchanged
private theorem safe85 : Safe ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ := by unchanged
private theorem safe86 : Safe ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax), 4⟩ := by unchanged
private theorem safe87 : Safe ⟨.shift .shr .q (.reg .rax) (.imm8 8), 4⟩ := by unchanged
private theorem safe88 : Safe ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := by unchanged
private theorem safe89 : Safe ⟨.jcc .ne (-17), 2⟩ := by unchanged

private theorem fromVput (bs : List UInt8) (i : Instr) (h : Quic.Vput.X86_64.decode bs = some i) : Safe i := by
  unfold Quic.Vput.X86_64.decode at h
  split at h <;> cases h
  · exact safe65
  · exact safe66
  · exact safe67
  · exact safe68
  · exact safe69
  · exact safe70
  · exact safe71
  · exact safe72
  · exact safe73
  · exact safe74
  · exact safe75
  · exact safe76
  · exact safe77
  · exact safe78
  · exact safe79
  · exact safe80
  · exact safe81
  · exact safe82
  · exact safe83
  · exact safe84
  · exact safe85
  · exact safe86
  · exact safe87
  · exact safe88
  · exact safe89
  · exact safe44
  · exact safe52
  · exact safe54

private theorem fromVlen (bs : List UInt8) (i : Instr) (h : Quic.Vlen.X86_64.decode bs = some i) : Safe i := by
  unfold Quic.Vlen.X86_64.decode at h
  split at h <;> cases h
  · exact safe53
  · exact safe54
  · exact safe55
  · exact safe56
  · exact safe57
  · exact safe58
  · exact safe59
  · exact safe60
  · exact safe61
  · exact safe62
  · exact safe63
  · exact safe64
  · exact safe44
  · exact safe52


def permitted : Decoded → Prop
  | .instruction i => Safe i
  | .undefined => True

private theorem checked : ∀ a ∈ sites, permitted a.decoded := by
  simp only [sites,List.forall_mem_cons,List.forall_mem_nil,true_and,
    and_true,permitted]
  repeat' apply And.intro
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11
  · exact safe12
  · exact safe13
  · exact safe14
  · exact safe15
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe22
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe31
  · exact safe32
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe33
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe31
  · exact safe34
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe35
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe36
  · exact safe37
  · exact safe38
  · exact safe39
  · exact safe40
  · exact safe41
  · exact safe42
  · exact safe43
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe44
  · exact safe45
  · exact safe46
  · exact safe47
  · exact safe48
  · exact safe49
  · exact safe50
  · exact safe51
  · exact safe52
  · intro a h; cases h

theorem fromWrapper {bs i} (h : decode bs = some (.instruction i)) : Safe i := by
  unfold decode at h
  obtain ⟨site,found,e⟩ := Option.map_eq_some_iff.mp h
  have yes := checked site (List.mem_of_find?_eq_some found)
  rw [e] at yes
  exact yes

theorem path {s t : Cpu} {base : Val} {stop : Cpu → Prop}
    (run : Prefix (advance base) stop s t) : context t = context s := by
  induction run with
  | done => rfl
  | @next a b c _ one _ tail =>
    refine tail.trans ?_
    unfold advance at one
    split at one
    · cases h : fetch base a with
      | none => rw [h] at one; cases one
      | some d =>
        rw [h] at one
        cases d with
        | undefined => cases one
        | instruction i =>
          cases one
          exact fromWrapper h a
    · split at one
      · cases h : widthFetch (widthBase base) a with
        | none => rw [h] at one; cases one
        | some i =>
          rw [h] at one
          cases one
          exact fromVlen _ _ h a
      · cases h : Quic.Vput.X86_64.fetch (writerBase base) a with
        | none => rw [h] at one; cases one
        | some i =>
          rw [h] at one
          cases one
          exact fromVput _ _ h a

end Quic.TPWrite.X86_64.Access
