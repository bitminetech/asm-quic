import Proofs.QuicPacketBuildX86Front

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

def inst428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r14+24)},rip := s.rip+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 428) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 24}), 4⟩] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) 428 ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst428

def inst432 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .d s.regs.rax (Value.bswap .d (Value.trunc .d s.regs.rax))},rip := s.rip+2}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 432) :
    Path engine os.profile a.b [observe s ⟨.bswap .d .rax, 2⟩] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) 432 ⟨.bswap .d .rax, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst432

def inst434 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst434 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 434) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst434 s) := by
  apply wrapperAt e.geometry (size os _) 434 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst434

def inst439 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d s.regs.rdx (Value.trunc .d s.regs.rax),rip := s.rip+2}

theorem at_inst439 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 439) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.mem {base := some .rdx}) (.reg .rax), 2⟩] s (inst439 s) := by
  apply wrapperAt e.geometry (size os _) 439 ⟨.mov .d (.mem {base := some .rdx}) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst439

def inst441 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx+4},flags := Flags.add .q s.regs.rdx 4 s.flags,rip := s.rip+4}

theorem at_inst441 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 441) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdx) (.imm 4), 4⟩] s (inst441 s) := by
  apply wrapperAt e.geometry (size os _) 441 ⟨.bin .add .q (.reg .rdx) (.imm 4), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst441

def inst445 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdx},rip := s.rip+3}

theorem at_inst445 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 445) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩] s (inst445 s) := by
  apply wrapperAt e.geometry (size os _) 445 ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst445

def inst448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 448) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) 448 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst448

def inst451 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+8) s.regs.rax,rip := s.rip+4}

theorem at_inst451 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 451) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rax), 4⟩] s (inst451 s) := by
  apply wrapperAt e.geometry (size os _) 451 ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst451

end Quic.PacketBuild.X86_64
