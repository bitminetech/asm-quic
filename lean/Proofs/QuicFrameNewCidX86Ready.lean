import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Total

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

structure Ready (a : Invocation os) (seq prior i n : Nat) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.b.conn
  src : s.regs.rbp = relativeAddress a.b.packet (i+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (i+1+n+16)
  seq : s.regs.r13 = BitVec.ofNat 64 seq
  prior : s.regs.r9 = BitVec.ofNat 64 prior
  len : s.regs.rcx = BitVec.ofNat 64 n

def readyLog (p : Buffers) : List Event :=
  [⟨p.entry + 225, 3, []⟩,
   ⟨p.entry + 228, 3, []⟩]

theorem ready (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (q : Counted a seq prior i n s) (p60 : At a s 225) :
    ∃ t, Runs a (readyLog a.b) s t ∧ Ready a seq.val prior.val i n t ∧
      At a t 231 := by
  have c := q.base
  have nextPos : BitVec.ofNat 64 (n+16) + BitVec.ofNat 64 (i+1) =
      BitVec.ofNat 64 (i+1+n+16) := by
    rw [← BitVec.ofNat_add, show n+16+(i+1) = i+1+n+16 by omega]
  let u61 := op4c01d6 s
  have r60 := site60 e p60
  have p61 : At a u61 228 := by
    refine ⟨?_,p60.live,p60.frame⟩
    change s.rip + 3 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 := op4c01d5 u61
  have r61 := site61 e p61
  have p62 : At a u62 231 := by
    refine ⟨?_,p61.live,p61.frame⟩
    change u61.rip + 3 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have run := r60.append (r61)
  refine ⟨u62,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,?_,q.output,?_,q.seq,q.prior,q.len⟩,p62⟩
  · simpa only [observe,readyLog,List.cons_append,List.nil_append,p60.pc,p61.pc] using run
  · change s.regs.rbp + s.regs.r10 = _
    rw [q.packet,q.cursor]; rfl
  · change s.regs.rsi + s.regs.r10 = _
    rw [q.need,q.cursor]; exact nextPos

end Quic.FrameNewCid.X86_64
