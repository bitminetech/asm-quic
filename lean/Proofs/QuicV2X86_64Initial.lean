import Proofs.QuicV2X86_64Leaf
import Proofs.QuicV2X86_64Path

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.TPInt.X86_64 (read_write_word)
variable {os : OS} {a : Call os} {s t : Cpu} {k : Public}

def enterMem (a : Call os) := (saved a).writeSize .q (fp a.key) (a.key.base + 36)

def firstCpu (a : Call os) :=
  let s := a.s
  let first := (saved a).readSize .q s.regs.rsi
  {s with
    regs := {s.regs with rbx := s.regs.rdi,rbp := first+s.regs.rdi,r12 := s.regs.rdx, rsp := fp a.key,rdx := fp a.key+56}
    mem := enterMem a
    flags := Flags.add .q first s.regs.rdi (Flags.sub .q (fp a.key+96) 88 s.flags)
    rip := a.key.base-57968}

theorem beginWalk (a : Call os) : walk a.key (beginRows a.key) a.s (firstCpu a) := by
  have pc : a.s.rip = a.key.base := a.pc
  have cnt : a.s.regs.rsi = a.key.count := rfl
  have p0 : a.s.regs.rsp-8#64 = fp a.key+136#64 := by change a.key.stack-8#64 = _;unfold fp;bv_omega
  have p1 : (fp a.key+136#64)-8#64 = fp a.key+128#64 := by bv_omega
  have p2 : (fp a.key+128#64)-8#64 = fp a.key+120#64 := by bv_omega
  have p3 : (fp a.key+120#64)-8#64 = fp a.key+112#64 := by bv_omega
  have p4 : (fp a.key+112#64)-8#64 = fp a.key+104#64 := by bv_omega
  have p5 : (fp a.key+104#64)-8#64 = fp a.key+96#64 := by bv_omega
  have low : fp a.key+96#64-88#64 = fp a.key+8#64 := by bv_omega
  simp (config := {decide := true}) [beginRows,firstCpu,enterMem,saved,stores,savedWords,relativeAddress,
    walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,cnt,p0,p1,p2,p3,p4,p5,low,BitVec.add_sub_cancel]

theorem start (a : Call os) :
    ∃ s, Route a.key.base a.s (events (beginRows a.key)) [] s ∧ Enter a s 36 ∧
      Arguments a.key s a.key.wire a.key.count a.key.extent ∧
      s.regs.rbx = a.key.wire ∧ s.regs.rbp = a.key.extent + a.key.wire ∧ s.regs.r12 = a.key.out := by
  obtain ⟨path,img,live,stable⟩ := segment (beginWalk a) (beginSafe a.grants) a.imageAt a.live a.code
  have w := (workSaved a).put 0 (by decide) (a.key.base+36)
  have work : Work a (firstCpu a).mem := by
    change Work a (enterMem a)
    simpa [relativeAddress,enterMem] using w
  refine ⟨firstCpu a,path,⟨rfl,live,stable,rfl,read_write_word ..,rfl,work,by decide⟩,
    ⟨rfl,rfl,work.extent,a.grants.wire,a.grants.size,?_,?_,a.grants.wireCan,a.grants.sizeCan⟩,
    rfl,congrArg (· + a.key.wire) (workSaved a).extent,rfl⟩
  · exact subApart (off := 56) (reverseApart a.grants.wireFrame) (by decide)
  · exact subApart (off := 56) (reverseApart a.grants.countFrame) (by decide)

end Quic.V2.X86_64
