import Proofs.QuicStreamFrameX86Byte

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

def inst342 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .d s.regs.rax (s.mem.readSize .d (s.regs.rsp+56))},rip := s.rip+4}

theorem at_inst342 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 342) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩] s (inst342 s) := by
  apply wrapperAt e.geometry (size os _) 342 ⟨.mov .d (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst342
  all_goals try rfl

def inst346 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := Value.writeView .d s.regs.rax (Value.trunc .d s.regs.rax ||| 14)},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rax ||| 14)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst346 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 346) :
    Path engine os.profile a.b [observe s ⟨.bin .or .d (.reg .rax) (.imm 14), 3⟩] s (inst346 s) := by
  apply wrapperAt e.geometry (size os _) 346 ⟨.bin .or .d (.reg .rax) (.imm 14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst346
  all_goals try rfl

def inst349 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.r13+56)},rip := s.rip+4}

theorem at_inst349 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 349) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 56}), 4⟩] s (inst349 s) := by
  apply wrapperAt e.geometry (size os _) 349 ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 56}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst349
  all_goals try rfl

def inst353 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+s.regs.r12},flags := Flags.add .q s.regs.rdi s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst353 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 353) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdi) (.reg .r12), 3⟩] s (inst353 s) := by
  apply wrapperAt e.geometry (size os _) 353 ⟨.bin .add .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst353
  all_goals try rfl

def inst356 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rdi (Value.trunc .b s.regs.rax),rip := s.rip+2}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 356) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) 356 ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst356
  all_goals try rfl

def inst358 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+1},flags := Flags.inc .q s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst358 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 358) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .rdi), 3⟩] s (inst358 s) := by
  apply wrapperAt e.geometry (size os _) 358 ⟨.un .inc .q (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst358
  all_goals try rfl

end Quic.StreamFrame.X86_64
