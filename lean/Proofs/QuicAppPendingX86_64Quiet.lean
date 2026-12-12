import Proofs.QuicAppPendingX86_64Run

namespace Quic.AppPending.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def ambient (s : Cpu) : Cpu :=
  { s with regs := default, rip := 0, flags := default, mem := default, oracle := default, ms := none }

private def Quiet (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

private theorem quietHalt (s : Cpu) (e : MsErr) : Quiet s (s.halt e) := by
  unfold Cpu.halt
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem quietRipChecked (s : Cpu) (a : Val) : Quiet s (s.setRipChecked a) := by
  unfold Cpu.setRipChecked
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact quietHalt s _

private def QuietCheck (off : Nat) : Prop :=
  ∀ s i, decode (image.drop off) = some i → Quiet s (step i s)

set_option hygiene false in
local macro "quiet_site" off:num inst:term "finishWith" finish:tactic : tactic => `(tactic| (
  intro s i dec
  have known : decode (image.drop $off) = some $inst := by decide +kernel
  cases Option.some.inj (known.symm.trans dec)
  have notLocked : ($inst : Instr).op.lockIllegal = false := by decide
  by_cases live : s.ms = none
  · have stopped : s.stopped = false := by simp [Cpu.stopped, live]
    (simp only [step, stopped, notLocked, wellFormed2, Operand.isMem,
      imulrEncodable, if_false, if_true, Bool.false_eq_true, Bool.not_true, Bool.not_false])
    $finish
  · have halted : s.stopped = true := by cases h : s.ms <;> simp_all [Cpu.stopped]
    simp only [step, halted, if_true]
    exact ⟨rfl, rfl, rfl⟩))

set_option hygiene false in
local macro "quiet_branch" : tactic => `(tactic| (
  split
  · exact quietRipChecked s _
  · exact ⟨rfl, rfl, rfl⟩))

set_option hygiene false in
local macro "quiet_return" : tactic => `(tactic| (
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact quietHalt s _))

private theorem quiet0 : QuietCheck 0 := by
  quiet_site 0 (⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet3 : QuietCheck 3 := by
  quiet_site 3 (⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet6 : QuietCheck 6 := by
  quiet_site 6 (⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet9 : QuietCheck 9 := by
  quiet_site 9 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet12 : QuietCheck 12 := by
  quiet_site 12 (⟨.jcc .e 30, 2⟩) finishWith quiet_branch

private theorem quiet14 : QuietCheck 14 := by
  quiet_site 14 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 2), 5⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet19 : QuietCheck 19 := by
  quiet_site 19 (⟨.jcc .ne 251, 6⟩) finishWith quiet_branch

private theorem quiet25 : QuietCheck 25 := by
  quiet_site 25 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 1336 }), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet32 : QuietCheck 32 := by
  quiet_site 32 (⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet35 : QuietCheck 35 := by
  quiet_site 35 (⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet38 : QuietCheck 38 := by
  quiet_site 38 (⟨.jcc .ne 232, 6⟩) finishWith quiet_branch

private theorem quiet44 : QuietCheck 44 := by
  quiet_site 44 (⟨.bin .test .q (.mem { base := some .rsi, disp := 72 }) (.imm 25024), 8⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet52 : QuietCheck 52 := by
  quiet_site 52 (⟨.jcc .ne 208, 6⟩) finishWith quiet_branch

private theorem quiet58 : QuietCheck 58 := by
  quiet_site 58 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 224 }) (.imm (-1)), 8⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet66 : QuietCheck 66 := by
  quiet_site 66 (⟨.jcc .ne 194, 6⟩) finishWith quiet_branch

private theorem quiet72 : QuietCheck 72 := by
  quiet_site 72 (⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet79 : QuietCheck 79 := by
  quiet_site 79 (⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2184 }), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet86 : QuietCheck 86 := by
  quiet_site 86 (⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet90 : QuietCheck 90 := by
  quiet_site 90 (⟨.jcc .e 180, 6⟩) finishWith quiet_branch

private theorem quiet96 : QuietCheck 96 := by
  quiet_site 96 (⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet103 : QuietCheck 103 := by
  quiet_site 103 (⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet106 : QuietCheck 106 := by
  quiet_site 106 (⟨.mov .q (.reg .r8) (.mem { base := some .r9, disp := 24 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet110 : QuietCheck 110 := by
  quiet_site 110 (⟨.bin .cmp .q (.mem { base := some .r9, disp := 32 }) (.imm (-1)), 5⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet115 : QuietCheck 115 := by
  quiet_site 115 (⟨.jcc .e (-31), 2⟩) finishWith quiet_branch

private theorem quiet117 : QuietCheck 117 := by
  quiet_site 117 (⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 48 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet121 : QuietCheck 121 := by
  quiet_site 121 (⟨.bin .test .d (.reg .r10) (.imm 1536), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet128 : QuietCheck 128 := by
  quiet_site 128 (⟨.jcc .ne 132, 6⟩) finishWith quiet_branch

private theorem quiet134 : QuietCheck 134 := by
  quiet_site 134 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet137 : QuietCheck 137 := by
  quiet_site 137 (⟨.jcc .e 84, 2⟩) finishWith quiet_branch

private theorem quiet139 : QuietCheck 139 := by
  quiet_site 139 (⟨.bin .test .d (.reg .r10) (.imm 4096), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet146 : QuietCheck 146 := by
  quiet_site 146 (⟨.jcc .e 9, 2⟩) finishWith quiet_branch

private theorem quiet148 : QuietCheck 148 := by
  quiet_site 148 (⟨.bin .test .d (.reg .r10) (.imm 256), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet155 : QuietCheck 155 := by
  quiet_site 155 (⟨.jcc .e 109, 2⟩) finishWith quiet_branch

private theorem quiet157 : QuietCheck 157 := by
  quiet_site 157 (⟨.bin .test .d (.reg .r10) (.imm 2048), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet164 : QuietCheck 164 := by
  quiet_site 164 (⟨.jcc .ne (-80), 2⟩) finishWith quiet_branch

private theorem quiet166 : QuietCheck 166 := by
  quiet_site 166 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet174 : QuietCheck 174 := by
  quiet_site 174 (⟨.jcc .ne 90, 2⟩) finishWith quiet_branch

private theorem quiet176 : QuietCheck 176 := by
  quiet_site 176 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet180 : QuietCheck 180 := by
  quiet_site 180 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet184 : QuietCheck 184 := by
  quiet_site 184 (⟨.jcc .e 26, 2⟩) finishWith quiet_branch

private theorem quiet186 : QuietCheck 186 := by
  quiet_site 186 (⟨.jcc .a (-102), 2⟩) finishWith quiet_branch

private theorem quiet188 : QuietCheck 188 := by
  quiet_site 188 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 120 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet192 : QuietCheck 192 := by
  quiet_site 192 (⟨.jcc .ae (-108), 2⟩) finishWith quiet_branch

private theorem quiet194 : QuietCheck 194 := by
  quiet_site 194 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 2120 }), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet201 : QuietCheck 201 := by
  quiet_site 201 (⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2112 }), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet208 : QuietCheck 208 := by
  quiet_site 208 (⟨.jcc .b 56, 2⟩) finishWith quiet_branch

private theorem quiet210 : QuietCheck 210 := by
  quiet_site 210 (⟨.jmp (.rel (-126)), 2⟩) finishWith exact quietRipChecked s _

private theorem quiet212 : QuietCheck 212 := by
  quiet_site 212 (⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet219 : QuietCheck 219 := by
  quiet_site 219 (⟨.jcc .ne 45, 2⟩) finishWith quiet_branch

private theorem quiet221 : QuietCheck 221 := by
  quiet_site 221 (⟨.jmp (.rel 29), 2⟩) finishWith exact quietRipChecked s _

private theorem quiet223 : QuietCheck 223 := by
  quiet_site 223 (⟨.bin .test .d (.reg .r10) (.imm 4224), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet230 : QuietCheck 230 := by
  quiet_site 230 (⟨.jcc .ne 34, 2⟩) finishWith quiet_branch

private theorem quiet232 : QuietCheck 232 := by
  quiet_site 232 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet240 : QuietCheck 240 := by
  quiet_site 240 (⟨.jcc .ne 24, 2⟩) finishWith quiet_branch

private theorem quiet242 : QuietCheck 242 := by
  quiet_site 242 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet246 : QuietCheck 246 := by
  quiet_site 246 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet250 : QuietCheck 250 := by
  quiet_site 250 (⟨.jcc .b 14, 2⟩) finishWith quiet_branch

private theorem quiet252 : QuietCheck 252 := by
  quiet_site 252 (⟨.bin .and .d (.reg .r10) (.imm 48), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet256 : QuietCheck 256 := by
  quiet_site 256 (⟨.bin .cmp .d (.reg .r10) (.imm 16), 4⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet260 : QuietCheck 260 := by
  quiet_site 260 (⟨.jcc .ne (-180), 6⟩) finishWith quiet_branch

private theorem quiet266 : QuietCheck 266 := by
  quiet_site 266 (⟨.mov .q (.mem { base := some .rcx }) (.imm 1), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet273 : QuietCheck 273 := by
  quiet_site 273 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet275 : QuietCheck 275 := by
  quiet_site 275 (⟨.ret, 1⟩) finishWith quiet_return

private theorem quiet276 : QuietCheck 276 := by
  quiet_site 276 (⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet283 : QuietCheck 283 := by
  quiet_site 283 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) finishWith exact ⟨rfl, rfl, rfl⟩

private theorem quiet285 : QuietCheck 285 := by
  quiet_site 285 (⟨.ret, 1⟩) finishWith quiet_return

private theorem quietPart0 (n : Nat) (atSite : n ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106]) : QuietCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet0
  · exact quiet3
  · exact quiet6
  · exact quiet9
  · exact quiet12
  · exact quiet14
  · exact quiet19
  · exact quiet25
  · exact quiet32
  · exact quiet35
  · exact quiet38
  · exact quiet44
  · exact quiet52
  · exact quiet58
  · exact quiet66
  · exact quiet72
  · exact quiet79
  · exact quiet86
  · exact quiet90
  · exact quiet96
  · exact quiet103
  · exact quiet106

private theorem quietPart1 (n : Nat) (atSite : n ∈ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194]) : QuietCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet110
  · exact quiet115
  · exact quiet117
  · exact quiet121
  · exact quiet128
  · exact quiet134
  · exact quiet137
  · exact quiet139
  · exact quiet146
  · exact quiet148
  · exact quiet155
  · exact quiet157
  · exact quiet164
  · exact quiet166
  · exact quiet174
  · exact quiet176
  · exact quiet180
  · exact quiet184
  · exact quiet186
  · exact quiet188
  · exact quiet192
  · exact quiet194

private theorem quietPart2 (n : Nat) (atSite : n ∈ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285]) : QuietCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet201
  · exact quiet208
  · exact quiet210
  · exact quiet212
  · exact quiet219
  · exact quiet221
  · exact quiet223
  · exact quiet230
  · exact quiet232
  · exact quiet240
  · exact quiet242
  · exact quiet246
  · exact quiet250
  · exact quiet252
  · exact quiet256
  · exact quiet260
  · exact quiet266
  · exact quiet273
  · exact quiet275
  · exact quiet276
  · exact quiet283
  · exact quiet285

theorem linkedQuiet {i : Nat} (inSites : i ∈ sites) : QuietCheck i := by
  rw [show sites = [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106] ++ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194] ++ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285] by decide] at inSites
  simp only [List.mem_append] at inSites
  rcases inSites with (left | middle) | right
  · exact quietPart0 i left
  · exact quietPart1 i middle
  · exact quietPart2 i right



private theorem allDecoded : (List.range image.length).all (fun i =>
    match decode (image.drop i) with
    | none => true
    | some inst => sites.any (fun off => decide (decode (image.drop off) = some inst))) = true := by
  decide +kernel

theorem quietSteps {base : Val} {n : Nat} {s t : Cpu} (steps : ExactSteps base n s t) :
    t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s := by
  induction steps with
  | done => exact ⟨rfl, rfl, rfl⟩
  | @next s t n off i _ _ _ _ decoded _ _ ih =>
    have within : off < image.length := by
      by_cases h : off < image.length
      · exact h
      · rw [List.drop_eq_nil_of_le (by omega)] at decoded
        contradiction
    have allowed := List.all_eq_true.mp allDecoded off (List.mem_range.mpr within)
    rw [decoded] at allowed
    obtain ⟨j, site, known⟩ := List.any_eq_true.mp allowed
    have safe := linkedQuiet site s i (of_decide_eq_true known)
    exact ⟨ih.1.trans safe.1, ih.2.1.trans safe.2.1, ih.2.2.trans safe.2.2⟩

end Quic.AppPending.X86_64
