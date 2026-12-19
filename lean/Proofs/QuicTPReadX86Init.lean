import Proofs.QuicTPReadX86Begin

namespace Quic.TPRead.X86_64

open X86
open Quic.Baseline Quic.TPRead.Registered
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

def init1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbp, rip := s.rip+1}

theorem atInit1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .rbp), 1⟩] s (init1 s) := by
  apply wrapperAt e.geometry (size os _) 1 ⟨.push .q (.reg .rbp), 1⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init1
  all_goals try rfl

def init2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r12, rip := s.rip+2}

theorem atInit2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r12), 2⟩] s (init2 s) := by
  apply wrapperAt e.geometry (size os _) 2 ⟨.push .q (.reg .r12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init2
  all_goals try rfl

def init3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r13, rip := s.rip+2}

theorem atInit3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 4) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r13), 2⟩] s (init3 s) := by
  apply wrapperAt e.geometry (size os _) 4 ⟨.push .q (.reg .r13), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init3
  all_goals try rfl

def init4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r14, rip := s.rip+2}

theorem atInit4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 6) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r14), 2⟩] s (init4 s) := by
  apply wrapperAt e.geometry (size os _) 6 ⟨.push .q (.reg .r14), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init4
  all_goals try rfl

def init5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r15, rip := s.rip+2}

theorem atInit5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 8) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r15), 2⟩] s (init5 s) := by
  apply wrapperAt e.geometry (size os _) 8 ⟨.push .q (.reg .r15), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init5
  all_goals try rfl

def init6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-200}, flags := Flags.sub .q s.regs.rsp 200 s.flags, rip := s.rip+7}

theorem atInit6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 10) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩] s (init6 s) := by
  apply wrapperAt e.geometry (size os _) 10 ⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init6
  all_goals try rfl

def init7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem atInit7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (init7 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init7
  all_goals try rfl

def init8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem atInit8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩] s (init8 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init8
  all_goals try rfl

def init9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsp+96}, rip := s.rip+5}

theorem atInit9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rbp {base := some .rsp, disp := 96}, 5⟩] s (init9 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.lea .q .rbp {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init9
  all_goals try rfl

def init10 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) 0, rip := s.rip+8}

theorem atInit10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 28) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩] s (init10 s) := by
  apply wrapperAt e.geometry (size os _) 28 ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init10
  all_goals try rfl

def init11 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp) 0, rip := s.rip+8}

theorem atInit11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 36) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp}) (.imm 0), 8⟩] s (init11 s) := by
  apply wrapperAt e.geometry (size os _) 36 ⟨.mov .q (.mem {base := some .rbp}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init11
  all_goals try rfl

def init12 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+8) 65527, rip := s.rip+8}

theorem atInit12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 44) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.imm 65527), 8⟩] s (init12 s) := by
  apply wrapperAt e.geometry (size os _) 44 ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.imm 65527), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init12
  all_goals try rfl

def init13 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+16) 0, rip := s.rip+8}

theorem atInit13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 52) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.imm 0), 8⟩] s (init13 s) := by
  apply wrapperAt e.geometry (size os _) 52 ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init13
  all_goals try rfl

def init14 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+24) 0, rip := s.rip+8}

theorem atInit14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 60) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.imm 0), 8⟩] s (init14 s) := by
  apply wrapperAt e.geometry (size os _) 60 ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init14
  all_goals try rfl

def init15 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+32) 0, rip := s.rip+8}

theorem atInit15 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 68) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.imm 0), 8⟩] s (init15 s) := by
  apply wrapperAt e.geometry (size os _) 68 ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init15
  all_goals try rfl

def init16 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+40) 0, rip := s.rip+8}

theorem atInit16 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 76) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.imm 0), 8⟩] s (init16 s) := by
  apply wrapperAt e.geometry (size os _) 76 ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.imm 0), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init16
  all_goals try rfl

def init17 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+48) 3, rip := s.rip+8}

theorem atInit17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 84) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.imm 3), 8⟩] s (init17 s) := by
  apply wrapperAt e.geometry (size os _) 84 ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.imm 3), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init17
  all_goals try rfl

def init18 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+56) 25000, rip := s.rip+8}

theorem atInit18 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 92) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 56}) (.imm 25000), 8⟩] s (init18 s) := by
  apply wrapperAt e.geometry (size os _) 92 ⟨.mov .q (.mem {base := some .rbp, disp := 56}) (.imm 25000), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init18
  all_goals try rfl

def init19 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+64) 2, rip := s.rip+8}

theorem atInit19 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 100) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 64}) (.imm 2), 8⟩] s (init19 s) := by
  apply wrapperAt e.geometry (size os _) 100 ⟨.mov .q (.mem {base := some .rbp, disp := 64}) (.imm 2), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init19
  all_goals try rfl

end Quic.TPRead.X86_64
