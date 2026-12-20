import Proofs.QuicStreamFrameX86Varints

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst173 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst173 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 173) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst173 s) := by
  apply wrapperAt e.geometry (size os _) 173 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst173
  all_goals try rfl

def inst178 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+(s.mem.readSize .q (s.regs.rsp+24))},flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+24)) s.flags,rip := s.rip+5}

theorem at_inst178 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 178) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst178 s) := by
  apply wrapperAt e.geometry (size os _) 178 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst178
  all_goals try rfl

def inst183 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+3},flags := Flags.add .q s.regs.rax 3 s.flags,rip := s.rip+4}

theorem at_inst183 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 183) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.imm 3), 4⟩] s (inst183 s) := by
  apply wrapperAt e.geometry (size os _) 183 ⟨.bin .add .q (.reg .rax) (.imm 3), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst183
  all_goals try rfl

def inst187 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r13+48)},rip := s.rip+4}

theorem at_inst187 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 187) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩] s (inst187 s) := by
  apply wrapperAt e.geometry (size os _) 187 ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst187
  all_goals try rfl

def inst191 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rax},flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst191 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 191) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩] s (inst191 s) := by
  apply wrapperAt e.geometry (size os _) 191 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst191
  all_goals try rfl

def inst194 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+294) else {s with rip := s.rip+6}

theorem at_inst194 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 194) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 294, 6⟩] s (inst194 s) := by
  apply wrapperAt e.geometry (size os _) 194 ⟨.jcc .b 294, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst194
  all_goals try rfl

end Quic.StreamFrame.X86_64
