import Proofs.QuicOnClientHelloX86InnerStart

namespace Quic.OnClientHello.X86_64.Inner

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

def inst1237 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags,rip := s.rip+5}

theorem at_inst1237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1237) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1237 s) := by
  apply wrapperAt e.geometry (size os _) 1237 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1237
  all_goals try rfl

def inst1242 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+(-425)) else {s with rip := s.rip+6}

theorem at_inst1242 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1242) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae (-425), 6⟩] s (inst1242 s) := by
  apply wrapperAt e.geometry (size os _) 1242 ⟨.jcc .ae (-425), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1242
  all_goals try rfl

def inst1248 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst1248 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1248) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst1248 s) := by
  apply wrapperAt e.geometry (size os _) 1248 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1248
  all_goals try rfl

def inst1251 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst1251 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1251) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1251 s) := by
  apply wrapperAt e.geometry (size os _) 1251 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1251
  all_goals try rfl

def inst1507 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags,rip := s.rip+5}

theorem at_inst1507 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1507) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1507 s) := by
  apply wrapperAt e.geometry (size os _) 1507 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1507
  all_goals try rfl

def inst1512 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+(-695)) else {s with rip := s.rip+6}

theorem at_inst1512 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1512) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae (-695), 6⟩] s (inst1512 s) := by
  apply wrapperAt e.geometry (size os _) 1512 ⟨.jcc .ae (-695), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1512
  all_goals try rfl

def inst1518 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst1518 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1518) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst1518 s) := by
  apply wrapperAt e.geometry (size os _) 1518 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1518
  all_goals try rfl

def inst1521 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst1521 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1521) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1521 s) := by
  apply wrapperAt e.geometry (size os _) 1521 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1521
  all_goals try rfl

def inst1785 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags,rip := s.rip+5}

theorem at_inst1785 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1785) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1785 s) := by
  apply wrapperAt e.geometry (size os _) 1785 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1785
  all_goals try rfl

def inst1790 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+(-973)) else {s with rip := s.rip+6}

theorem at_inst1790 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1790) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae (-973), 6⟩] s (inst1790 s) := by
  apply wrapperAt e.geometry (size os _) 1790 ⟨.jcc .ae (-973), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1790
  all_goals try rfl

def inst1796 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst1796 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1796) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst1796 s) := by
  apply wrapperAt e.geometry (size os _) 1796 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1796
  all_goals try rfl

def inst1799 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst1799 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1799) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst1799 s) := by
  apply wrapperAt e.geometry (size os _) 1799 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1799
  all_goals try rfl

end Quic.OnClientHello.X86_64.Inner
