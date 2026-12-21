import Proofs.QuicConnTellX86Epilogue

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def inst174 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+24))},rip := s.rip+4}

theorem at_inst174 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 174) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩] s (inst174 s) := by
  apply wrapperAt e.geometry (size os _) 174 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst174
  all_goals try rfl

def inst178 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+24) s.regs.rax,rip := s.rip+4}

theorem at_inst178 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 178) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩] s (inst178 s) := by
  apply wrapperAt e.geometry (size os _) 178 ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst178
  all_goals try rfl

def inst182 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+16))},rip := s.rip+4}

theorem at_inst182 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 182) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩] s (inst182 s) := by
  apply wrapperAt e.geometry (size os _) 182 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst182
  all_goals try rfl

def inst186 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (s.regs.rax ^^^ 1)},flags := Flags.logic .q (s.regs.rax ^^^ 1) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst186 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 186) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .q (.reg .rax) (.imm 1), 4⟩] s (inst186 s) := by
  apply wrapperAt e.geometry (size os _) 186 ⟨.bin .xor .q (.reg .rax) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst186
  all_goals try rfl

def inst190 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+32) s.regs.rax,rip := s.rip+4}

theorem at_inst190 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 190) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rax), 4⟩] s (inst190 s) := by
  apply wrapperAt e.geometry (size os _) 190 ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst190
  all_goals try rfl

def inst194 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+32))},rip := s.rip+4}

theorem at_inst194 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 194) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 32}), 4⟩] s (inst194 s) := by
  apply wrapperAt e.geometry (size os _) 194 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst194
  all_goals try rfl

def inst198 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+40) s.regs.rax,rip := s.rip+4}

theorem at_inst198 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 198) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rax), 4⟩] s (inst198 s) := by
  apply wrapperAt e.geometry (size os _) 198 ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst198
  all_goals try rfl

def inst202 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst202 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 202) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbp, disp := 48}, 4⟩] s (inst202 s) := by
  apply wrapperAt e.geometry (size os _) 202 ⟨.lea .q .rdi {base := some .rbp, disp := 48}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst202
  all_goals try rfl

def inst206 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rbx+40)},rip := s.rip+4}

theorem at_inst206 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 206) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩] s (inst206 s) := by
  apply wrapperAt e.geometry (size os _) 206 ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst206
  all_goals try rfl

def inst210 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32},rip := s.rip+5}

theorem at_inst210 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 210) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩] s (inst210 s) := by
  apply wrapperAt e.geometry (size os _) 210 ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst210
  all_goals try rfl

def inst215 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdx,rip := s.rip+5}

theorem at_inst215 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 215) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩] s (inst215 s) := by
  apply wrapperAt e.geometry (size os _) 215 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst215
  all_goals try rfl

def inst220 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 220) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) 220 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst220
  all_goals try rfl

def inst230 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q (s.regs.rbx+2384))},rip := s.rip+7}

theorem at_inst230 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 230) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 2384}), 7⟩] s (inst230 s) := by
  apply wrapperAt e.geometry (size os _) 230 ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 2384}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst230
  all_goals try rfl

def inst237 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+80) s.regs.rdx,rip := s.rip+4}

theorem at_inst237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 237) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .rdx), 4⟩] s (inst237 s) := by
  apply wrapperAt e.geometry (size os _) 237 ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst237
  all_goals try rfl

def inst241 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rbp+88)},rip := s.rip+4}

theorem at_inst241 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 241) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩] s (inst241 s) := by
  apply wrapperAt e.geometry (size os _) 241 ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst241
  all_goals try rfl

def inst245 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rbx+2392)},rip := s.rip+7}

theorem at_inst245 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 245) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 2392}, 7⟩] s (inst245 s) := by
  apply wrapperAt e.geometry (size os _) 245 ⟨.lea .q .rsi {base := some .rbx, disp := 2392}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst245
  all_goals try rfl

def inst252 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdx,rip := s.rip+5}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 252) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) 252 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst252
  all_goals try rfl

def inst257 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst257 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 257) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst257 s) := by
  apply wrapperAt e.geometry (size os _) 257 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst257
  all_goals try rfl

def inst267 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+72))},rip := s.rip+4}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl

def inst271 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (s.regs.rax ||| 1)},flags := Flags.logic .q (s.regs.rax ||| 1) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst271 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 271) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rax) (.imm 1), 4⟩] s (inst271 s) := by
  apply wrapperAt e.geometry (size os _) 271 ⟨.bin .or .q (.reg .rax) (.imm 1), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst271
  all_goals try rfl

def inst275 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (s.regs.rax &&& (-3))},flags := Flags.logic .q (s.regs.rax &&& (-3)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst275 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 275) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rax) (.imm (-3)), 4⟩] s (inst275 s) := by
  apply wrapperAt e.geometry (size os _) 275 ⟨.bin .and .q (.reg .rax) (.imm (-3)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst275
  all_goals try rfl

def inst279 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+72) s.regs.rax,rip := s.rip+4}

theorem at_inst279 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 279) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩] s (inst279 s) := by
  apply wrapperAt e.geometry (size os _) 279 ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst279
  all_goals try rfl

end Quic.ConnTell.X86_64
