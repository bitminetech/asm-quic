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

def inst399 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+72))},rip := s.rip+4}

theorem at_inst399 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 399) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩] s (inst399 s) := by
  apply wrapperAt e.geometry (size os _) 399 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst399
  all_goals try rfl

def inst403 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 4) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 4), 6⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.bin .test .q (.reg .rax) (.imm 4), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst409 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+254) else {s with rip := s.rip+6}

theorem at_inst409 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 409) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 254, 6⟩] s (inst409 s) := by
  apply wrapperAt e.geometry (size os _) 409 ⟨.jcc .e 254, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst409
  all_goals try rfl

def inst415 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 3 s.flags,rip := s.rip+5}

theorem at_inst415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 415) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩] s (inst415 s) := by
  apply wrapperAt e.geometry (size os _) 415 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst415
  all_goals try rfl

def inst420 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+243) else {s with rip := s.rip+6}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 420) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 243, 6⟩] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) 420 ⟨.jcc .b 243, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst420
  all_goals try rfl

def inst426 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst426 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 426) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩] s (inst426 s) := by
  apply wrapperAt e.geometry (size os _) 426 ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst426
  all_goals try rfl

def inst432 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+110) else {s with rip := s.rip+2}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 110, 2⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.jcc .ne 110, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst432
  all_goals try rfl

def inst434 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem at_inst434 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 434) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩] s (inst434 s) := by
  apply wrapperAt e.geometry (size os _) 434 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst434
  all_goals try rfl

def inst439 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+219) else {s with rip := s.rip+6}

theorem at_inst439 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 439) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 219, 6⟩] s (inst439 s) := by
  apply wrapperAt e.geometry (size os _) 439 ⟨.jcc .ne 219, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst439
  all_goals try rfl

def inst445 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst445 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 445) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst445 s) := by
  apply wrapperAt e.geometry (size os _) 445 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst445
  all_goals try rfl

def inst448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst448
  all_goals try rfl

def inst451 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst451 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 451) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst451 s) := by
  apply wrapperAt e.geometry (size os _) 451 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst451
  all_goals try rfl

def inst461 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+32))},rip := s.rip+5}

theorem at_inst461 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 461) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst461 s) := by
  apply wrapperAt e.geometry (size os _) 461 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst461
  all_goals try rfl

def inst466 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 48 s.flags,rip := s.rip+4}

theorem at_inst466 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 466) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩] s (inst466 s) := by
  apply wrapperAt e.geometry (size os _) 466 ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst466
  all_goals try rfl

def inst470 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+193) else {s with rip := s.rip+6}

theorem at_inst470 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 470) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 193, 6⟩] s (inst470 s) := by
  apply wrapperAt e.geometry (size os _) 470 ⟨.jcc .b 193, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst470
  all_goals try rfl

end Quic.ConnTell.X86_64
