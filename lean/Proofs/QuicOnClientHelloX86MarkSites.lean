import Proofs.QuicOnClientHelloRemember
import Proofs.QuicOnClientHelloX86Arrive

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

def inst2282 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 16) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst2282 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2282) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 16), 4⟩] s (inst2282 s) := by
  apply wrapperAt e.geometry (size os _) 2282 ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 16), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2282
  all_goals try rfl

def inst2286 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+172) else {s with rip := s.rip+6}

theorem at_inst2286 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2286) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 172, 6⟩] s (inst2286 s) := by
  apply wrapperAt e.geometry (size os _) 2286 ⟨.jcc .ne 172, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2286
  all_goals try rfl

def inst2292 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rax,rip := s.rip+5}

theorem at_inst2292 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2292) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩] s (inst2292 s) := by
  apply wrapperAt e.geometry (size os _) 2292 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2292
  all_goals try rfl

def inst2297 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.r12,rip := s.rip+5}

theorem at_inst2297 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2297) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r12), 5⟩] s (inst2297 s) := by
  apply wrapperAt e.geometry (size os _) 2297 ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r12), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2297
  all_goals try rfl

def inst2302 (s : Cpu) : Cpu :=
  let v := (s.mem.readSize .b s.regs.rsp ||| 16) &&& 255
  {s.undefBit.2 with mem := s.mem.writeSize .b s.regs.rsp v,flags := Flags.logic .b v s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst2302 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2302) :
    Path engine os.profile a.b [observe s ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 16), 4⟩] s (inst2302 s) := by
  apply wrapperAt e.geometry (size os _) 2302 ⟨.bin .or .b (.mem {base := some .rsp}) (.imm 16), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2302
  all_goals try rfl

def inst2306 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-1488))

theorem at_inst2306 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2306) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-1488)), 5⟩] s (inst2306 s) := by
  apply wrapperAt e.geometry (size os _) 2306 ⟨.jmp (.rel (-1488)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2306
  all_goals try rfl

end Quic.OnClientHello.X86_64
