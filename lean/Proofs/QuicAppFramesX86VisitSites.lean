import Proofs.QuicAppFramesX86IndexFinish

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst909 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+88)},rip := s.rip+5}

theorem at_inst909 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 909) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩] s (inst909 s) := by
  apply wrapperAt e.geometry (size os _) 909 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst909
  all_goals try rfl

def inst914 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r15+s.regs.rax},rip := s.rip+4}

theorem at_inst914 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 914) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩] s (inst914 s) := by
  apply wrapperAt e.geometry (size os _) 914 ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst914
  all_goals try rfl

def inst918 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+24)},rip := s.rip+4}

theorem at_inst918 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 918) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩] s (inst918 s) := by
  apply wrapperAt e.geometry (size os _) 918 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst918
  all_goals try rfl

def inst922 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rcx,rip := s.rip+5}

theorem at_inst922 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 922) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩] s (inst922 s) := by
  apply wrapperAt e.geometry (size os _) 922 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst922
  all_goals try rfl

def inst927 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rax+32)) 18446744073709551615 s.flags,rip := s.rip+5}

theorem at_inst927 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 927) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rax, disp := 32}) (.imm (-1)), 5⟩] s (inst927 s) := by
  apply wrapperAt e.geometry (size os _) 927 ⟨.bin .cmp .q (.mem {base := some .rax, disp := 32}) (.imm (-1)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst927
  all_goals try rfl

def inst932 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(-67)) else {s with rip := s.rip+2}

theorem at_inst932 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 932) :
    Path engine os.profile a.b [observe s ⟨.jcc .e (-67), 2⟩] s (inst932 s) := by
  apply wrapperAt e.geometry (size os _) 932 ⟨.jcc .e (-67), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst932
  all_goals try rfl

end Quic.AppFrames.X86_64
