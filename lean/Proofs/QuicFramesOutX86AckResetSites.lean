import Proofs.QuicFramesOutAckReply
import Proofs.QuicFramesOutX86AckBack

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst236 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 236) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) 236 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst236
  all_goals try rfl

def inst241 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst241 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 241) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst241 s) := by
  apply wrapperAt e.geometry (size os _) 241 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst241
  all_goals try rfl

def inst244 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+358) else {s with rip := s.rip+6}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 244) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 358, 6⟩] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) 244 ⟨.jcc .e 358, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst244
  all_goals try rfl

def inst250 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r13+s.regs.rax+18446744073709550432},rip := s.rip+8}

theorem at_inst250 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 250) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r12 {base := some .r13, index := some .rax, disp := -1184}, 8⟩] s (inst250 s) := by
  apply wrapperAt e.geometry (size os _) 250 ⟨.lea .q .r12 {base := some .r13, index := some .rax, disp := -1184}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst250
  all_goals try rfl

def inst258 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+40) 0,rip := s.rip+8}

theorem at_inst258 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 258) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 40}) (.imm 0), 8⟩] s (inst258 s) := by
  apply wrapperAt e.geometry (size os _) 258 ⟨.mov .q (.mem {base := some .r14, disp := 40}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst258
  all_goals try rfl

def inst266 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+48) 18446744073709551615,rip := s.rip+8}

theorem at_inst266 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 266) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 48}) (.imm (-1)), 8⟩] s (inst266 s) := by
  apply wrapperAt e.geometry (size os _) 266 ⟨.mov .q (.mem {base := some .r14, disp := 48}) (.imm (-1)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst266
  all_goals try rfl

def inst274 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.r14 (s.mem.readSize .q s.regs.r14 &&& 18446744073709551599),flags := Flags.logic .q (s.mem.readSize .q s.regs.r14 &&& 18446744073709551599) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst274 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 274) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .r14}) (.imm (-17)), 4⟩] s (inst274 s) := by
  apply wrapperAt e.geometry (size os _) 274 ⟨.bin .and .q (.mem {base := some .r14}) (.imm (-17)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst274
  all_goals try rfl

def inst278 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+325)

theorem at_inst278 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 278) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 325), 5⟩] s (inst278 s) := by
  apply wrapperAt e.geometry (size os _) 278 ⟨.jmp (.rel 325), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst278
  all_goals try rfl

end Quic.FramesOut.X86_64
