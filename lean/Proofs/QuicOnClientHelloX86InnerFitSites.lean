import Proofs.QuicOnClientHelloX86InnerSize

namespace Quic.OnClientHello.X86_64.Inner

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

def inst1219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst1219 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1219) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst1219 s) := by
  apply wrapperAt e.geometry (size os _) 1219 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1219
  all_goals try rfl

def inst1223 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1223 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1223) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩] s (inst1223 s) := by
  apply wrapperAt e.geometry (size os _) 1223 ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1223
  all_goals try rfl

def inst1226 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+1232) else {s with rip := s.rip+6}

theorem at_inst1226 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1226) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 1232, 6⟩] s (inst1226 s) := by
  apply wrapperAt e.geometry (size os _) 1226 ⟨.jcc .ne 1232, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1226
  all_goals try rfl

def inst1232 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rcx,rip := s.rip+5}

theorem at_inst1232 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1232) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩] s (inst1232 s) := by
  apply wrapperAt e.geometry (size os _) 1232 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1232
  all_goals try rfl

def inst1489 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst1489 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1489) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst1489 s) := by
  apply wrapperAt e.geometry (size os _) 1489 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1489
  all_goals try rfl

def inst1493 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1493 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1493) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩] s (inst1493 s) := by
  apply wrapperAt e.geometry (size os _) 1493 ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1493
  all_goals try rfl

def inst1496 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+962) else {s with rip := s.rip+6}

theorem at_inst1496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1496) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 962, 6⟩] s (inst1496 s) := by
  apply wrapperAt e.geometry (size os _) 1496 ⟨.jcc .ne 962, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1496
  all_goals try rfl

def inst1502 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rcx,rip := s.rip+5}

theorem at_inst1502 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1502) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩] s (inst1502 s) := by
  apply wrapperAt e.geometry (size os _) 1502 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1502
  all_goals try rfl

def inst1767 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst1767 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1767) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst1767 s) := by
  apply wrapperAt e.geometry (size os _) 1767 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1767
  all_goals try rfl

def inst1771 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1771 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1771) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩] s (inst1771 s) := by
  apply wrapperAt e.geometry (size os _) 1771 ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1771
  all_goals try rfl

def inst1774 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+684) else {s with rip := s.rip+6}

theorem at_inst1774 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1774) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 684, 6⟩] s (inst1774 s) := by
  apply wrapperAt e.geometry (size os _) 1774 ⟨.jcc .ne 684, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1774
  all_goals try rfl

def inst1780 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rcx,rip := s.rip+5}

theorem at_inst1780 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1780) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩] s (inst1780 s) := by
  apply wrapperAt e.geometry (size os _) 1780 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1780
  all_goals try rfl

end Quic.OnClientHello.X86_64.Inner
