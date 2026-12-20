import Proofs.QuicStreamFrameX86LengthRun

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

def inst227 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rsi,rip := s.rip+5}

theorem at_inst227 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 227) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩] s (inst227 s) := by
  apply wrapperAt e.geometry (size os _) 227 ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst227
  all_goals try rfl

def inst232 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rdx,rip := s.rip+5}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 232) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) 232 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst232
  all_goals try rfl

def inst237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 237) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst237 s) := by
  apply wrapperAt e.geometry (size os _) 237 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst237
  all_goals try rfl

def inst241 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+120) s.regs.rcx,rip := s.rip+5}

theorem at_inst241 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 241) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩] s (inst241 s) := by
  apply wrapperAt e.geometry (size os _) 241 ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst241
  all_goals try rfl

def inst246 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r13+56)},rip := s.rip+4}

theorem at_inst246 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 246) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 56}), 4⟩] s (inst246 s) := by
  apply wrapperAt e.geometry (size os _) 246 ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 56}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst246
  all_goals try rfl

def inst250 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rcx},flags := Flags.add .q s.regs.rax s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst250 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 250) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩] s (inst250 s) := by
  apply wrapperAt e.geometry (size os _) 250 ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst250
  all_goals try rfl

def inst253 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) s.regs.rax,rip := s.rip+5}

theorem at_inst253 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 253) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩] s (inst253 s) := by
  apply wrapperAt e.geometry (size os _) 253 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst253
  all_goals try rfl

def inst258 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.mem.readSize .q (s.regs.r13+48)},flags := Flags.add .q s.regs.rcx (s.mem.readSize .q (s.regs.r13+48)) s.flags,rip := s.rip+4}

theorem at_inst258 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 258) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩] s (inst258 s) := by
  apply wrapperAt e.geometry (size os _) 258 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst258
  all_goals try rfl

def inst262 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) s.regs.rcx,rip := s.rip+5}

theorem at_inst262 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 262) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩] s (inst262 s) := by
  apply wrapperAt e.geometry (size os _) 262 ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst262
  all_goals try rfl

def inst267 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl

def inst272 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 272) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) 272 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst272
  all_goals try rfl

end Quic.StreamFrame.X86_64
