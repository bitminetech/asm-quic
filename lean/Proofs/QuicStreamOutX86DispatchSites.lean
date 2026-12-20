import Proofs.QuicStreamOutX86ThroughWriter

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

def inst1263 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1263 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1263) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst1263 s) := by
  apply wrapperAt e.geometry (size os _) 1263 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1263
  all_goals try rfl

def inst1266 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+71) else {s with rip := s.rip+2}

theorem at_inst1266 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1266) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 71, 2⟩] s (inst1266 s) := by
  apply wrapperAt e.geometry (size os _) 1266 ⟨.jcc .ne 71, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1266
  all_goals try rfl

def inst1268 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+72)},rip := s.rip+5}

theorem at_inst1268 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1268) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst1268 s) := by
  apply wrapperAt e.geometry (size os _) 1268 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1268
  all_goals try rfl

def inst1273 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1273 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1273) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩] s (inst1273 s) := by
  apply wrapperAt e.geometry (size os _) 1273 ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1273
  all_goals try rfl

def inst1276 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+61) else {s with rip := s.rip+2}

theorem at_inst1276 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1276) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 61, 2⟩] s (inst1276 s) := by
  apply wrapperAt e.geometry (size os _) 1276 ⟨.jcc .e 61, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1276
  all_goals try rfl

def inst1278 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rdx},flags := Flags.add .q s.regs.r12 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst1278 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1278) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.reg .rdx), 3⟩] s (inst1278 s) := by
  apply wrapperAt e.geometry (size os _) 1278 ⟨.bin .add .q (.reg .r12) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1278
  all_goals try rfl

def inst1281 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst1281 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1281) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst1281 s) := by
  apply wrapperAt e.geometry (size os _) 1281 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1281
  all_goals try rfl

def inst1286 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .d (s.mem.readSize .d (s.regs.rsp+80)) 0 s.flags,rip := s.rip+5}

theorem at_inst1286 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1286) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .d (.mem {base := some .rsp, disp := 80}) (.imm 0), 5⟩] s (inst1286 s) := by
  apply wrapperAt e.geometry (size os _) 1286 ⟨.bin .cmp .d (.mem {base := some .rsp, disp := 80}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1286
  all_goals try rfl

def inst1291 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+(-355)) else {s with rip := s.rip+6}

theorem at_inst1291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1291) :
    Path engine os.profile a.b [observe s ⟨.jcc .e (-355), 6⟩] s (inst1291 s) := by
  apply wrapperAt e.geometry (size os _) 1291 ⟨.jcc .e (-355), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1291
  all_goals try rfl

def inst1297 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .d (s.mem.readSize .d (s.regs.rsp+80)) 1 s.flags,rip := s.rip+5}

theorem at_inst1297 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1297) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .d (.mem {base := some .rsp, disp := 80}) (.imm 1), 5⟩] s (inst1297 s) := by
  apply wrapperAt e.geometry (size os _) 1297 ⟨.bin .cmp .d (.mem {base := some .rsp, disp := 80}) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1297
  all_goals try rfl

def inst1302 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+(-259)) else {s with rip := s.rip+6}

theorem at_inst1302 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1302) :
    Path engine os.profile a.b [observe s ⟨.jcc .e (-259), 6⟩] s (inst1302 s) := by
  apply wrapperAt e.geometry (size os _) 1302 ⟨.jcc .e (-259), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1302
  all_goals try rfl

end Quic.StreamOut.X86_64
