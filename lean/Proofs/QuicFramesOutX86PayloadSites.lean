import Proofs.QuicFramesOutX86ThroughCopy

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst867 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.r14+368)},rip := s.rip+7}

theorem at_inst867 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 867) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .r14, disp := 368}), 7⟩] s (inst867 s) := by
  apply wrapperAt e.geometry (size os _) 867 ⟨.mov .q (.reg .rsi) (.mem {base := some .r14, disp := 368}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst867
  all_goals try rfl

def inst874 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r15},flags := Flags.add .q s.regs.rsi s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst874 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 874) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩] s (inst874 s) := by
  apply wrapperAt e.geometry (size os _) 874 ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst874
  all_goals try rfl

def inst877 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.mem.readSize .q (s.regs.rsp+112)},flags := Flags.add .q s.regs.rsi (s.mem.readSize .q (s.regs.rsp+112)) s.flags,rip := s.rip+5}

theorem at_inst877 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 877) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 112}), 5⟩] s (inst877 s) := by
  apply wrapperAt e.geometry (size os _) 877 ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 112}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst877
  all_goals try rfl

def inst882 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst882 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 882) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 120}), 5⟩] s (inst882 s) := by
  apply wrapperAt e.geometry (size os _) 882 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst882
  all_goals try rfl

def inst887 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi},rip := s.rip+3}

theorem at_inst887 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 887) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩] s (inst887 s) := by
  apply wrapperAt e.geometry (size os _) 887 ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst887
  all_goals try rfl

def inst890 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi},flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst890 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 890) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩] s (inst890 s) := by
  apply wrapperAt e.geometry (size os _) 890 ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst890
  all_goals try rfl

def inst893 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((s.regs.rcx &&& 255) &&& 7) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst893 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 893) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩] s (inst893 s) := by
  apply wrapperAt e.geometry (size os _) 893 ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst893
  all_goals try rfl

def inst896 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+51) else {s with rip := s.rip+2}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 896) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 51, 2⟩] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) 896 ⟨.jcc .ne 51, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst896
  all_goals try rfl

def inst898 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+144) s.regs.rdx,rip := s.rip+8}

theorem at_inst898 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 898) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .rdx), 8⟩] s (inst898 s) := by
  apply wrapperAt e.geometry (size os _) 898 ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .rdx), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst898
  all_goals try rfl

def inst906 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx},rip := s.rip+4}

theorem at_inst906 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 906) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rdi,index := some .rdx}, 4⟩] s (inst906 s) := by
  apply wrapperAt e.geometry (size os _) 906 ⟨.lea .q .rcx {base := some .rdi,index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst906
  all_goals try rfl

def inst910 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+152) s.regs.rcx,rip := s.rip+8}

theorem at_inst910 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 910) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rcx), 8⟩] s (inst910 s) := by
  apply wrapperAt e.geometry (size os _) 910 ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rcx), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst910
  all_goals try rfl

def inst918 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+144},rip := s.rip+8}

theorem at_inst918 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 918) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp,disp := 144}, 8⟩] s (inst918 s) := by
  apply wrapperAt e.geometry (size os _) 918 ⟨.lea .q .rdx {base := some .rsp,disp := 144}, 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst918
  all_goals try rfl

def inst931 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+144)},rip := s.rip+8}

theorem at_inst931 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 931) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 144}), 8⟩] s (inst931 s) := by
  apply wrapperAt e.geometry (size os _) 931 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 144}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst931
  all_goals try rfl

def inst939 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+152)},rip := s.rip+8}

theorem at_inst939 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 939) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 152}), 8⟩] s (inst939 s) := by
  apply wrapperAt e.geometry (size os _) 939 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 152}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst939
  all_goals try rfl

def inst947 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+8)

theorem at_inst947 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 947) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 8), 2⟩] s (inst947 s) := by
  apply wrapperAt e.geometry (size os _) 947 ⟨.jmp (.rel 8), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst947
  all_goals try rfl

def inst949 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst949 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 949) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst949 s) := by
  apply wrapperAt e.geometry (size os _) 949 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst949
  all_goals try rfl

def inst954 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst954 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 954) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst954 s) := by
  apply wrapperAt e.geometry (size os _) 954 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst954
  all_goals try rfl

def inst957 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst957 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 957) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst957 s) := by
  apply wrapperAt e.geometry (size os _) 957 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst957
  all_goals try rfl

end Quic.FramesOut.X86_64
