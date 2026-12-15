import Proofs.QuicV2X86_64Cond

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t : Cpu} {k : Public}

def stageMem (k : Public) (s : Cpu) :=
  ((s.mem.writeSize .q (fp k+72) s.regs.rdi).writeSize .q (fp k+80) s.regs.rsi).writeSize .q
    (fp k+48) (count k)

def setupCpu (k : Public) (s : Cpu) : Cpu :=
  let n := s.regs.rsi - s.regs.rdi
  let f := Flags.sub .q n 8 (Flags.sub .q s.regs.rsi s.regs.rdi s.flags)
  {(logic {s with flags := f} .d 0) with
    regs := {s.regs with r8 := count k,rcx := 8,r9 := 0}
    mem := stageMem k s
    rip := k.base + 102}

theorem setupWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+66) (sp : s.regs.rsp = fp k+8)
    (n : count k = if 8 < (s.regs.rsi-s.regs.rdi).toNat then 8 else s.regs.rsi-s.regs.rdi) :
    walk k (setupRows k) s (setupCpu k s) := by
  have flag : Cc.eval .a (Flags.sub .q (s.regs.rsi-s.regs.rdi) 8#64
      (Flags.sub .q s.regs.rsi s.regs.rdi s.flags)) =
      decide (8 < (s.regs.rsi-s.regs.rdi).toNat) := cmpA ..
  split at n
  · rename_i yes
    rw [decide_eq_true yes] at flag
    simp (config := {decide := true}) [setupRows,setupCpu,stageMem,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,n,flag]
  · rename_i no
    rw [decide_eq_false no] at flag
    simp (config := {decide := true}) [setupRows,setupCpu,stageMem,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,n,flag]

def loopCpu (k : Public) (s : Cpu) :=
  let x := s.mem.readSize .b (s.regs.rdi + s.regs.r9)
  let next := s.regs.r9+1
  {s with
    regs := {s.regs with rax := Value.writeView .b s.regs.rax x, r9 := next}
    rip := if next.toNat < s.regs.r8.toNat then k.base+102 else k.base+119
    flags := Flags.sub .q next s.regs.r8 (Flags.inc .q s.regs.r9 s.flags)
    mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32)
      (Value.trunc .b (Value.writeView .b s.regs.rax x))}

theorem loopWalk (k : Public) (s : Cpu) (j : Nat) (pc : s.rip = k.base+102)
    (sp : s.regs.rsp = fp k+8) (src : s.regs.rdi = cursor k) (idx : s.regs.r9 = BitVec.ofNat 64 j) :
    walk k (copyRows k j) s (loopCpu k s) := by
  simp (config := {decide := true}) [loopCpu,copyRows,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,relativeAddress,pc,sp,src,idx,cmpB]
  all_goals simp [Value.uval,Value.trunc_q,BitVec.add_comm,BitVec.add_assoc]
  all_goals bv_omega

theorem loopMem (s : Cpu) (k : Public) :
    (loopCpu k s).mem = s.mem.write (s.regs.rsp+s.regs.r9+32) (s.mem.read (s.regs.rdi+s.regs.r9)) := by
  simp [loopCpu,Mem.writeSize,Mem.writeN,Mem.readSize,Mem.readN,Value.trunc,Value.writeView,Size.mask]
  all_goals try rw [show ∀ x : BitVec 8, x &&& 255#8 &&& 255#8 = x from by decide +kernel]

def callCpu (k : Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rdi := fp k+40,rsi := fp k+48,rdx := fp k+56,rsp := fp k}
    rip := k.base-57968
    mem := s.mem.writeSize .q (fp k) (k.base+139)}

theorem callWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+119) (sp : s.regs.rsp = fp k+8) :
    walk k (callRows k) s (callCpu k s) := by
  simp (config := {decide := true}) [callCpu,callRows,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,BitVec.add_sub_cancel]

def checkedCpu (k : Public) (s : Cpu) : Cpu :=
  {(logic s .q s.regs.rax) with
    regs := {s.regs with rdi := s.mem.readSize .q (fp k+72),rsi := s.mem.readSize .q (fp k+80)}
    rip := if s.regs.rax ≠ 0 then k.base+169 else k.base+154}

theorem checkWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+139) (sp : s.regs.rsp = fp k+8) :
    walk k (checkRows k) s (checkedCpu k s) := by
  simp (config := {decide := true}) [checkedCpu,checkRows,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,testNE]

end Quic.V2.X86_64
