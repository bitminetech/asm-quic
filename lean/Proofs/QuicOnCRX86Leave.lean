import Proofs.QuicOnCRBaseline
import Expected.QuicOnCRX86Machine
import Proofs.QuicOnCRX86Enter
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.HeapAlloc.Registered (offset_in)

def rear (b : Buffers) : List Event :=
  [⟨b.entry+457,3,[(.write,b.output,8)]⟩,⟨b.entry+460,7,[]⟩,
   ⟨b.entry+467,1,[(.read,b.sp-16,8)]⟩,⟨b.entry+468,1,[(.read,b.sp-8,8)]⟩,
   ⟨b.entry+469,1,[(.read,b.sp,8)]⟩]

theorem leave {v : Nat} (e : Loaded load a) (h : Here a (.publish v) s) (hv : v < 2^64) :
    ∃ t, Runs a (rear a.b) s t ∧ Finished (machine os) a t v := by
  have f := h.fixed
  have p : At a s 457 := h.pc
  have out := e.geometry.answerCell
  have val : s.regs.rax = BitVec.ofNat 64 v := h.regs
  have r0 := site110 e p
  let u := op488902 s
  have mem : u.mem = s.mem.writeSize .q a.b.output (BitVec.ofNat 64 v) := by
    change s.mem.writeSize .q (s.regs.rdx+0) s.regs.rax = _
    simp [val,f.dst]
  have fr : Framed a u := by
    apply p.frame.extend
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun _ hi => .inl (offset_in e.geometry.answer out hi))
  have p1 : At a u 460 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  let w := op48c7c000000000 u
  have p2 : At a w 467 := by
    refine ⟨?_,p.live,fr⟩
    change u.rip + 7 = _
    rw [p1.pc,BitVec.add_assoc]; rfl
  let y := op5d w
  have p3 : At a y 468 := by
    refine ⟨?_,p.live,fr⟩
    change w.rip + 1 = _
    rw [p2.pc,BitVec.add_assoc]; rfl
  let z := op5b y
  have p4 : At a z 469 := by
    refine ⟨?_,p.live,fr⟩
    change y.rip + 1 = _
    rw [p3.pc,BitVec.add_assoc]; rfl
  have x1 : w.regs.rsp = a.b.sp-16 := f.sp
  have x2 : y.regs.rsp = a.b.sp-8 := by
    change w.regs.rsp+8 = _
    rw [x1,show a.b.sp-16 = a.b.sp-8-8 by rw [BitVec.sub_sub]; rfl,BitVec.sub_add_cancel]
  have x3 : z.regs.rsp = a.b.sp := by
    change y.regs.rsp+8 = _
    rw [x2,BitVec.sub_add_cancel]
  obtain ⟨c8,c16,ret,apart,high⟩ := savedSpace e
  have stackRead {x} (hit : inside (a.b.stack os.profile) x 8) :
      u.mem.readSize .q x = wordAt (saved a) x := by
    rw [read_word _ _ (subvalid e.geometry.stack hit),mem,store8_bytes _ _ _ (subvalid e.geometry.answer out),
      wordPreserved _ _ _ _ (apartWords (e.geometry.outputSep _ (by simp)) out hit),f.mem,savedBytes e]
  have ra : z.mem.readSize .q z.regs.rsp = a.b.ret := by
    change u.mem.readSize .q z.regs.rsp = _
    rw [x3,stackRead ret,saved,wordPreserved _ _ _ _ (.inl (by omega)),
      wordPreserved _ _ _ _ (.inl high)]
    exact (read_word _ _ (subvalid e.geometry.stack ret)).symm.trans e.returning
  have r4 := site114 e p4 (by rw [ra]; exact e.canonicalReturn)
  have path := r0.append ((site111 e p1).append ((site112 e p2).append ((site113 e p3).append r4)))
  let t := opc3 z
  have bp : t.regs.rbp = a.initial.regs.rbp := by
    change u.mem.readSize .q w.regs.rsp = _
    rw [x1,stackRead (savedStack e c16),saved,wordWritten]
  have bx : t.regs.rbx = a.initial.regs.rbx := by
    change u.mem.readSize .q y.regs.rsp = _
    rw [x2,stackRead (savedStack e c8),saved,wordPreserved _ _ _ _ (.inl apart),wordWritten]
  have sp : t.regs.rsp = a.initial.regs.rsp+8 := by
    change z.regs.rsp+8 = _
    rw [x3,e.stack]
  refine ⟨t,?_,congrArg some ra,rfl,?_,fun x away => fr.outside x away,
    ra,sp,p.live,?_,f.other⟩
  · simpa [rear,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,
      p.pc,p1.pc,p2.pc,p3.pc,p4.pc,f.dst,x1,x2,x3] using path
  · change readLE (bytes u.mem) a.b.output.toNat 8 = v
    rw [mem,store8_bytes _ _ _ (subvalid e.geometry.answer out)]
    exact writtenResult hv _ _
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx
    · exact bp
    · exact f.r12
    · exact f.r13
    · exact f.r14
    · exact f.r15

end Quic.OnCR.X86_64
