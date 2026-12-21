import Proofs.QuicPacketBuildX86FramesBack
import Proofs.QuicPacketBuildX86Epilogue
import Proofs.QuicPacketBuildDelivery

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst511 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_inst511 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 511) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst511 s) := by
  apply wrapperAt e.geometry (size os _) 511 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst511
  all_goals try rfl

def inst516 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 516) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) 516 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst516
  all_goals try rfl

def inst519 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+13) else {s with rip := s.rip+2}

theorem at_inst519 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 519) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 13, 2⟩] s (inst519 s) := by
  apply wrapperAt e.geometry (size os _) 519 ⟨.jcc .e 13, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst519
  all_goals try rfl

def inst521 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+16) s.regs.rax,rip := s.rip+4}

theorem at_inst521 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 521) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .rax), 4⟩] s (inst521 s) := by
  apply wrapperAt e.geometry (size os _) 521 ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst521
  all_goals try rfl

def inst525 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem at_inst525 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 525) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst525 s) := by
  apply wrapperAt e.geometry (size os _) 525 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst525
  all_goals try rfl

def inst530 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+8) (s.mem.readSize .q (s.regs.rcx+8)+1), flags := Flags.inc .q (s.mem.readSize .q (s.regs.rcx+8)) s.flags,rip := s.rip+4}

theorem at_inst530 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 530) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.mem {base := some .rcx, disp := 8}), 4⟩] s (inst530 s) := by
  apply wrapperAt e.geometry (size os _) 530 ⟨.un .inc .q (.mem {base := some .rcx, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst530
  all_goals try rfl

def inst534 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst534 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 534) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst534 s) := by
  apply wrapperAt e.geometry (size os _) 534 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst534
  all_goals try rfl

end Quic.PacketBuild.X86_64
