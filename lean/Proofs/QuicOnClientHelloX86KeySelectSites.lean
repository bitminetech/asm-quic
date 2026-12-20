import Proofs.QuicOnClientHelloSelectKey
import Proofs.QuicOnClientHelloX86KeyCompare

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst2053 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst2053 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2053) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst2053 s) := by
  apply wrapperAt e.geometry (size os _) 2053 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2053
  all_goals try rfl

def inst2058 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.r8,rip := s.rip+5}

theorem at_inst2058 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2058) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩] s (inst2058 s) := by
  apply wrapperAt e.geometry (size os _) 2058 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2058
  all_goals try rfl

def inst2063 (s : Cpu) : Cpu :=
  let v := (s.mem.readSize .b s.regs.rsp ||| 128) &&& 255
  {s.undefBit.2 with mem := s.mem.writeSize .b s.regs.rsp v,flags := Flags.logic .b v s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst2063 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2063) :
    Path engine os.profile a.b [observe s ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 128), 4⟩] s (inst2063 s) := by
  apply wrapperAt e.geometry (size os _) 2063 ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 128), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2063
  all_goals try rfl

def inst2067 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+34)

theorem at_inst2067 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2067) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 34), 2⟩] s (inst2067 s) := by
  apply wrapperAt e.geometry (size os _) 2067 ⟨.jmp (.rel 34), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2067
  all_goals try rfl

def inst2089 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst2089 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2089) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst2089 s) := by
  apply wrapperAt e.geometry (size os _) 2089 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2089
  all_goals try rfl

def inst2094 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.r8,rip := s.rip+5}

theorem at_inst2094 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2094) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩] s (inst2094 s) := by
  apply wrapperAt e.geometry (size os _) 2094 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2094
  all_goals try rfl

def inst2099 (s : Cpu) : Cpu :=
  let v := (s.mem.readSize .b s.regs.rsp ||| 128) &&& 255
  {s.undefBit.2 with mem := s.mem.writeSize .b s.regs.rsp v,flags := Flags.logic .b v s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst2099 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2099) :
    Path engine os.profile a.b [observe s ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 128), 4⟩] s (inst2099 s) := by
  apply wrapperAt e.geometry (size os _) 2099 ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 128), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2099
  all_goals try rfl

def inst2103 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rcx},rip := s.rip+3}

theorem at_inst2103 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2103) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩] s (inst2103 s) := by
  apply wrapperAt e.geometry (size os _) 2103 ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2103
  all_goals try rfl

def inst2106 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-326))

theorem at_inst2106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2106) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-326)), 5⟩] s (inst2106 s) := by
  apply wrapperAt e.geometry (size os _) 2106 ⟨.jmp (.rel (-326)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2106
  all_goals try rfl

end Quic.OnClientHello.X86_64
