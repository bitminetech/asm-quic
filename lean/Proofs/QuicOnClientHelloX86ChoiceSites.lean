import Proofs.QuicOnClientHelloX86Parse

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

def inst2311 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.rsp},rip := s.rip+4}

theorem at_inst2311 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2311) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (inst2311 s) := by
  apply wrapperAt e.geometry (size os _) 2311 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2311
  all_goals try rfl

def inst2315 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 1) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2315 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2315) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 1), 2⟩] s (inst2315 s) := by
  apply wrapperAt e.geometry (size os _) 2315 ⟨.bin .test .b (.reg .rax) (.imm 1), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2315
  all_goals try rfl

def inst2317 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+155) else {s with rip := s.rip+6}

theorem at_inst2317 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2317) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 155, 6⟩] s (inst2317 s) := by
  apply wrapperAt e.geometry (size os _) 2317 ⟨.jcc .e 155, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2317
  all_goals try rfl

def inst2323 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 2) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2323 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2323) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 2), 2⟩] s (inst2323 s) := by
  apply wrapperAt e.geometry (size os _) 2323 ⟨.bin .test .b (.reg .rax) (.imm 2), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2323
  all_goals try rfl

def inst2325 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+154) else {s with rip := s.rip+6}

theorem at_inst2325 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2325) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 154, 6⟩] s (inst2325 s) := by
  apply wrapperAt e.geometry (size os _) 2325 ⟨.jcc .e 154, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2325
  all_goals try rfl

def inst2331 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 4) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2331 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2331) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 4), 2⟩] s (inst2331 s) := by
  apply wrapperAt e.geometry (size os _) 2331 ⟨.bin .test .b (.reg .rax) (.imm 4), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2331
  all_goals try rfl

def inst2333 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+146) else {s with rip := s.rip+6}

theorem at_inst2333 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2333) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 146, 6⟩] s (inst2333 s) := by
  apply wrapperAt e.geometry (size os _) 2333 ⟨.jcc .e 146, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2333
  all_goals try rfl

def inst2339 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 8) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2339 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2339) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 8), 2⟩] s (inst2339 s) := by
  apply wrapperAt e.geometry (size os _) 2339 ⟨.bin .test .b (.reg .rax) (.imm 8), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2339
  all_goals try rfl

def inst2341 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+145) else {s with rip := s.rip+6}

theorem at_inst2341 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2341) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 145, 6⟩] s (inst2341 s) := by
  apply wrapperAt e.geometry (size os _) 2341 ⟨.jcc .e 145, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2341
  all_goals try rfl

def inst2347 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 16) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2347 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2347) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 16), 2⟩] s (inst2347 s) := by
  apply wrapperAt e.geometry (size os _) 2347 ⟨.bin .test .b (.reg .rax) (.imm 16), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2347
  all_goals try rfl

def inst2349 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+151) else {s with rip := s.rip+6}

theorem at_inst2349 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2349) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 151, 6⟩] s (inst2349 s) := by
  apply wrapperAt e.geometry (size os _) 2349 ⟨.jcc .e 151, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2349
  all_goals try rfl

def inst2405 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 32) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2405 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2405) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 32), 2⟩] s (inst2405 s) := by
  apply wrapperAt e.geometry (size os _) 2405 ⟨.bin .test .b (.reg .rax) (.imm 32), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2405
  all_goals try rfl

def inst2407 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+10) else {s with rip := s.rip+2}

theorem at_inst2407 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2407) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 10, 2⟩] s (inst2407 s) := by
  apply wrapperAt e.geometry (size os _) 2407 ⟨.jcc .ne 10, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2407
  all_goals try rfl

def inst2415 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 64) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2415) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 64), 2⟩] s (inst2415 s) := by
  apply wrapperAt e.geometry (size os _) 2415 ⟨.bin .test .b (.reg .rax) (.imm 64), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2415
  all_goals try rfl

def inst2417 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+66) else {s with rip := s.rip+2}

theorem at_inst2417 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2417) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 66, 2⟩] s (inst2417 s) := by
  apply wrapperAt e.geometry (size os _) 2417 ⟨.jcc .e 66, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2417
  all_goals try rfl

def inst2355 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rax &&& 255) &&& 128) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst2355 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2355) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rax) (.imm 128), 2⟩] s (inst2355 s) := by
  apply wrapperAt e.geometry (size os _) 2355 ⟨.bin .test .b (.reg .rax) (.imm 128), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2355
  all_goals try rfl

def inst2357 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem at_inst2357 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2357) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 30, 2⟩] s (inst2357 s) := by
  apply wrapperAt e.geometry (size os _) 2357 ⟨.jcc .e 30, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2357
  all_goals try rfl

end Quic.OnClientHello.X86_64
