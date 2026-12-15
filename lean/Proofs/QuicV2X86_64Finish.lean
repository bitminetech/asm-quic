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

def badCpu (k : Public) (s : Cpu) : Cpu :=
  let z := logic (logic s .d 0) .d 0
  {(logic z .q 0) with
    regs := {s.regs with rax := 2,rdx := 0}
    rip := k.base + 204}

theorem badWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+169) :
    walk k (badRows k) s (badCpu k s) := by
  simp (config := {decide := true}) [badRows,badCpu,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,testE]

def nextCursor (s : Cpu) := s.mem.readSize .q (s.regs.rsp+48) + s.regs.rdi
def secondValue (s : Cpu) := s.mem.readSize .q (s.regs.rsp+56)
def publish (s : Cpu) :=
  ((s.mem.writeSize .q s.regs.r12 s.regs.r13).writeSize .q (s.regs.r12+8) (secondValue s)).writeSize
    .q (s.regs.r12+16) (nextCursor s - s.regs.rbx)

def goodCpu (k : Public) (s : Cpu) : Cpu :=
  let n := nextCursor s
  let added := {s with flags := Flags.add .q (s.mem.readSize .q (s.regs.rsp+48)) s.regs.rdi s.flags}
  let tested := logic added .q n
  let final := {tested with flags := Flags.sub .q n s.regs.rbx tested.flags}
  {(logic final .d 0) with
    regs := {s.regs with rax := 0,rdx := secondValue s}
    mem := publish s
    rip := k.base+204}

theorem goodWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+154) (sp : s.regs.rsp = fp k+8)
    (out : s.regs.r12 = k.out) (next : nextCursor s ≠ 0) : walk k (goodRows k) s (goodCpu k s) := by
  simp [nextCursor,sp,BitVec.add_assoc] at next
  simp (config := {decide := true}) [goodRows,goodCpu,publish,nextCursor,secondValue,
    walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,out,testE,next,Value.isZero,Value.trunc_q]

def exitCpu (k : Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with
      rsp := k.stack+8
      r15 := s.mem.readSize .q (fp k+96)
      r14 := s.mem.readSize .q (fp k+104)
      r13 := s.mem.readSize .q (fp k+112)
      r12 := s.mem.readSize .q (fp k+120)
      rbp := s.mem.readSize .q (fp k+128)
      rbx := s.mem.readSize .q (fp k+136)}
    flags := Flags.add .q (fp k+8) 88 s.flags
    rip := k.resume}

theorem endWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+204) (sp : s.regs.rsp = fp k+8)
    (ret : s.mem.readSize .q k.stack = k.resume) (can : canonical k.resume = true) :
    walk k (endRows k) s (exitCpu k s) := by
  have top : fp k+144#64 = k.stack := BitVec.sub_add_cancel ..
  have after : fp k+152#64 = k.stack + 8#64 := by unfold fp;bv_omega
  simp (config := {decide := true}) [endRows,exitCpu,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,top,after,ret,can]

end Quic.V2.X86_64
