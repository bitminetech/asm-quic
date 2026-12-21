import Proofs.QuicStreamTellX86DataCopy

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst425 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst425 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 425) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst425 s) := by
  apply wrapperAt e.geometry (size os _) 425 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst425
  all_goals try rfl

def inst430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+312) (s.mem.readSize .q (s.regs.rbp+312)+s.regs.rax),flags := Flags.add .q (s.mem.readSize .q (s.regs.rbp+312)) s.regs.rax s.flags,rip := s.rip+7}

theorem at_inst430 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 430) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.mem {base := some .rbp, disp := 312}) (.reg .rax), 7⟩] s (inst430 s) := by
  apply wrapperAt e.geometry (size os _) 430 ⟨.bin .add .q (.mem {base := some .rbp, disp := 312}) (.reg .rax), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst430
  all_goals try rfl

def inst437 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2144) (s.mem.readSize .q (s.regs.rbx+2144)+s.regs.rax),flags := Flags.add .q (s.mem.readSize .q (s.regs.rbx+2144)) s.regs.rax s.flags,rip := s.rip+7}

theorem at_inst437 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 437) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.mem {base := some .rbx, disp := 2144}) (.reg .rax), 7⟩] s (inst437 s) := by
  apply wrapperAt e.geometry (size os _) 437 ⟨.bin .add .q (.mem {base := some .rbx, disp := 2144}) (.reg .rax), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst437
  all_goals try rfl

def inst444 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r13+16)},rip := s.rip+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 444) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 16}), 4⟩] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) 444 ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst448
  all_goals try rfl

def inst451 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+37) else {s with rip := s.rip+2}

theorem at_inst451 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 451) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 37, 2⟩] s (inst451 s) := by
  apply wrapperAt e.geometry (size os _) 451 ⟨.jcc .b 37, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst451
  all_goals try rfl

end Quic.StreamTell.X86_64
