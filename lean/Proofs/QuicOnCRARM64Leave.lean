import Proofs.QuicOnCRBaseline
import Expected.QuicOnCRARM64Machine
import Proofs.QuicOnCRARM64Enter
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.HeapAlloc.Registered (offset_in)

def rear (b : Buffers) : List Event :=
  [⟨b.entry+468,4,[(.write,b.output,8)]⟩,⟨b.entry+472,4,[]⟩,⟨b.entry+476,4,[]⟩]

theorem leave {v : Nat} (e : Loaded load a) (h : Here a (.publish v) s) (hv : v < 2^64) :
    ∃ t, Runs a (rear a.b) s t ∧ Finished (machine os) a t v := by
  have f := h.fixed
  have p : At a s 468 := h.pc
  have out := e.geometry.answerCell
  have val : reg s 8 = BitVec.ofNat 64 v := h.regs
  have step := site117 e p (by rw [f.dst]; exact Framed.write e p.frame _ _ (.inl out))
  let u := opf9000048 s
  have mem : u.mem = s.mem.write64 a.b.output (BitVec.ofNat 64 v) := by
    change s.mem.write64 (reg s 2) (reg s 8) = _
    rw [val,f.dst]
  have fr : Framed a u := by
    apply p.frame.extend
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun _ hi => .inl (offset_in e.geometry.answer out hi))
  have p1 : At a u 472 := by
    refine ⟨?_,p.live,fr⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  let w := opd2800000 u
  have p2 : At a w 476 := by
    refine ⟨?_,p.live,fr⟩
    change u.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]; rfl
  let t := opd65f03c0 w
  have path := step.append ((site118 e p1).append (site119 e p2))
  have pc : t.pc = a.b.ret := f.x30.trans e.returning
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat →
      t.readReg64 (.gpr j) = a.initial.readReg64 (.gpr j) := by
    intro j bound
    have cases : j = 18#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨ j = 31#5 := by
      bv_omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f.x18
    · exact f.x19
    · exact f.x20
    · exact f.x21
    · exact f.x22
    · exact f.x23
    · exact f.x24
    · exact f.x25
    · exact f.x26
    · exact f.x27
    · exact f.x28
    · exact f.x29
    · exact f.x30
    · rfl
  refine ⟨t,?_,congrArg some pc,rfl,?_,fun x away => fr.outside x away,pc,f.sp,p.live,
    f.vec,f.thread,f.fpsr,registers,MemoryFrame.perm fr⟩
  · simpa only [observe,rear,List.cons_append,List.nil_append,f.dst] using path
  · change readLE (bytes u.mem) a.b.output.toNat 8 = v
    rw [mem,store8_bytes _ _ _ (subvalid e.geometry.answer out)]
    exact writtenResult hv _ _

end Quic.OnCR.ARM64
