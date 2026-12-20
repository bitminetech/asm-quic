import Proofs.QuicOnClientHelloX86InnerElement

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

def inst1358 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 772 s.flags,rip := s.rip+7}

theorem at_inst1358 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1358) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 772), 7⟩] s (inst1358 s) := by
  apply wrapperAt e.geometry (size os _) 1358 ⟨.bin .cmp .q (.reg .rdx) (.imm 772), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1358
  all_goals try rfl

def inst1365 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+(-134)) else {s with rip := s.rip+6}

theorem at_inst1365 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1365) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (-134), 6⟩] s (inst1365 s) := by
  apply wrapperAt e.geometry (size os _) 1365 ⟨.jcc .ne (-134), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1365
  all_goals try rfl

def inst1371 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 1
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst1371 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1371) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 1), 5⟩] s (inst1371 s) := by
  apply wrapperAt e.geometry (size os _) 1371 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1371
  all_goals try rfl

def inst1376 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-144))

theorem at_inst1376 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1376) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-144)), 5⟩] s (inst1376 s) := by
  apply wrapperAt e.geometry (size os _) 1376 ⟨.jmp (.rel (-144)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1376
  all_goals try rfl

def inst1628 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 29 s.flags,rip := s.rip+4}

theorem at_inst1628 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1628) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 29), 4⟩] s (inst1628 s) := by
  apply wrapperAt e.geometry (size os _) 1628 ⟨.bin .cmp .q (.reg .rdx) (.imm 29), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1628
  all_goals try rfl

def inst1632 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(5)) else {s with rip := s.rip+2}

theorem at_inst1632 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1632) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (5), 2⟩] s (inst1632 s) := by
  apply wrapperAt e.geometry (size os _) 1632 ⟨.jcc .ne (5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1632
  all_goals try rfl

def inst1634 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 32
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst1634 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1634) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 32), 5⟩] s (inst1634 s) := by
  apply wrapperAt e.geometry (size os _) 1634 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 32), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1634
  all_goals try rfl

def inst1639 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 23 s.flags,rip := s.rip+4}

theorem at_inst1639 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1639) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 23), 4⟩] s (inst1639 s) := by
  apply wrapperAt e.geometry (size os _) 1639 ⟨.bin .cmp .q (.reg .rdx) (.imm 23), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1639
  all_goals try rfl

def inst1643 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+(-142)) else {s with rip := s.rip+6}

theorem at_inst1643 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1643) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (-142), 6⟩] s (inst1643 s) := by
  apply wrapperAt e.geometry (size os _) 1643 ⟨.jcc .ne (-142), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1643
  all_goals try rfl

def inst1649 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 64
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst1649 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1649) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 64), 5⟩] s (inst1649 s) := by
  apply wrapperAt e.geometry (size os _) 1649 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 64), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1649
  all_goals try rfl

def inst1654 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-152))

theorem at_inst1654 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1654) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-152)), 5⟩] s (inst1654 s) := by
  apply wrapperAt e.geometry (size os _) 1654 ⟨.jmp (.rel (-152)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1654
  all_goals try rfl

end Quic.OnClientHello.X86_64
