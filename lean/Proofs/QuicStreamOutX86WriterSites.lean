import Proofs.QuicStreamOutX86WriterReturn

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

def inst1163 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rsp+80) (s.regs.rax &&& 4294967295),rip := s.rip+4}

theorem at_inst1163 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1163) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.reg .rax), 4⟩] s (inst1163 s) := by
  apply wrapperAt e.geometry (size os _) 1163 ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1163
  all_goals try rfl

def inst1167 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rdi,rip := s.rip+4}

theorem at_inst1167 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1167) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩] s (inst1167 s) := by
  apply wrapperAt e.geometry (size os _) 1167 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1167
  all_goals try rfl

def inst1171 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rsi,rip := s.rip+5}

theorem at_inst1171 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1171) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩] s (inst1171 s) := by
  apply wrapperAt e.geometry (size os _) 1171 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1171
  all_goals try rfl

def inst1176 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rdx,rip := s.rip+5}

theorem at_inst1176 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1176) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩] s (inst1176 s) := by
  apply wrapperAt e.geometry (size os _) 1176 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1176
  all_goals try rfl

def inst1181 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+88)},rip := s.rip+5}

theorem at_inst1181 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1181) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩] s (inst1181 s) := by
  apply wrapperAt e.geometry (size os _) 1181 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1181
  all_goals try rfl

def inst1186 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax,rip := s.rip+5}

theorem at_inst1186 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1186) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (inst1186 s) := by
  apply wrapperAt e.geometry (size os _) 1186 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1186
  all_goals try rfl

def inst1191 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst1191 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1191) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst1191 s) := by
  apply wrapperAt e.geometry (size os _) 1191 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1191
  all_goals try rfl

def inst1194 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst1194 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1194) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst1194 s) := by
  apply wrapperAt e.geometry (size os _) 1194 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1194
  all_goals try rfl

def inst1197 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst1197 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1197) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (inst1197 s) := by
  apply wrapperAt e.geometry (size os _) 1197 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1197
  all_goals try rfl

def inst1202 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+112)},rip := s.rip+5}

theorem at_inst1202 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1202) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 112}), 5⟩] s (inst1202 s) := by
  apply wrapperAt e.geometry (size os _) 1202 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 112}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1202
  all_goals try rfl

def inst1207 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst1207 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1207) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩] s (inst1207 s) := by
  apply wrapperAt e.geometry (size os _) 1207 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1207
  all_goals try rfl

def inst1212 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst1212 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1212) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst1212 s) := by
  apply wrapperAt e.geometry (size os _) 1212 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1212
  all_goals try rfl

def inst1215 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1215 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1215) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst1215 s) := by
  apply wrapperAt e.geometry (size os _) 1215 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1215
  all_goals try rfl

def inst1218 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rax,rip := s.rip+5}

theorem at_inst1218 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1218) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩] s (inst1218 s) := by
  apply wrapperAt e.geometry (size os _) 1218 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1218
  all_goals try rfl

def inst1223 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12},rip := s.rip+3}

theorem at_inst1223 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1223) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (inst1223 s) := by
  apply wrapperAt e.geometry (size os _) 1223 ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1223
  all_goals try rfl

def inst1226 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 7},flags := Flags.logic .d (s.regs.rax &&& 7) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1226 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1226) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩] s (inst1226 s) := by
  apply wrapperAt e.geometry (size os _) 1226 ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1226
  all_goals try rfl

def inst1229 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax,rip := s.rip+5}

theorem at_inst1229 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1229) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩] s (inst1229 s) := by
  apply wrapperAt e.geometry (size os _) 1229 ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1229
  all_goals try rfl

def inst1234 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst1234 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1234) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst1234 s) := by
  apply wrapperAt e.geometry (size os _) 1234 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1234
  all_goals try rfl

def inst1237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem at_inst1237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1237) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (inst1237 s) := by
  apply wrapperAt e.geometry (size os _) 1237 ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1237
  all_goals try rfl

def inst1240 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp},rip := s.rip+3}

theorem at_inst1240 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1240) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩] s (inst1240 s) := by
  apply wrapperAt e.geometry (size os _) 1240 ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1240
  all_goals try rfl

def inst1243 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r14},rip := s.rip+3}

theorem at_inst1243 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1243) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (inst1243 s) := by
  apply wrapperAt e.geometry (size os _) 1243 ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1243
  all_goals try rfl

def inst1246 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r12},rip := s.rip+3}

theorem at_inst1246 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1246) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .r12), 3⟩] s (inst1246 s) := by
  apply wrapperAt e.geometry (size os _) 1246 ⟨.mov .q (.reg .r8) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1246
  all_goals try rfl

def inst1249 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r8 := s.regs.r8 &&& (-8)},flags := Flags.logic .q (s.regs.r8 &&& (-8)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst1249 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1249) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .r8) (.imm (-8)), 4⟩] s (inst1249 s) := by
  apply wrapperAt e.geometry (size os _) 1249 ⟨.bin .and .q (.reg .r8) (.imm (-8)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1249
  all_goals try rfl

def inst1253 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst1253 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1253) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r9 {base := some .rsp, disp := 64}, 5⟩] s (inst1253 s) := by
  apply wrapperAt e.geometry (size os _) 1253 ⟨.lea .q .r9 {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1253
  all_goals try rfl

end Quic.StreamOut.X86_64
