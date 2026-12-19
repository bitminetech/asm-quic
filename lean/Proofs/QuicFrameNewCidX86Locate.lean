import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Header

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


structure Positioned (a : Invocation os) (seq prior : Varint) (i : Nat) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  stop : s.regs.rsi = BitVec.ofNat 64 a.input.q.stop
  cursor : s.regs.r10 = BitVec.ofNat 64 i
  seq : s.regs.r13 = BitVec.ofNat 64 seq.val
  prior : s.regs.r9 = BitVec.ofNat 64 prior.val

def locateLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 141, 5, [(.read, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 146, 5, [(.read, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 151, 3, []⟩]

theorem locate (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Parsed a s seq prior i) :
    ∃ t, Runs a (locateLog os a.b) s t ∧ Positioned a seq prior i t ∧
      At a t 154 := by
  have h := q.state.reading.fixed
  have c := h.base
  have p41 := q.pc
  have cell8 := e.geometry.args_fit 8 (by decide) (by decide)
  have word8 : wordAt (bytes s.mem) (a.b.staged os.profile + BitVec.ofNat 64 8) = BitVec.ofNat 64 seq.val := h.words 1 (by simp [prefixWords])
  have addr8 : s.regs.rsp + 40 = (a.b.staged os.profile + BitVec.ofNat 64 8) := by
    rw [c.sp,args_eq _ os,BitVec.add_assoc]; rfl
  have val41 : s.mem.readSize .q (s.regs.rsp+40) = BitVec.ofNat 64 seq.val := by
    rw [addr8]
    exact (read_word _ _ cell8.fit).trans word8
  let u42 := op4c8b6c2428 s
  have r41 := site41 e p41
  have p42 : At a u42 146 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change s.rip + 5 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have cell0 := e.geometry.args_fit 0 (by decide) (by decide)
  have word0 : wordAt (bytes s.mem) (a.b.staged os.profile + BitVec.ofNat 64 0) = BitVec.ofNat 64 a.b.conn := h.words 0 (by simp [prefixWords])
  have addr0 : s.regs.rsp + 32 = (a.b.staged os.profile + BitVec.ofNat 64 0) := by
    rw [c.sp,args_eq _ os,BitVec.add_assoc]; rfl
  have val42 : s.mem.readSize .q (s.regs.rsp+32) = BitVec.ofNat 64 a.b.conn := by
    rw [addr0]
    exact (read_word _ _ cell0.fit).trans word0
  let u43 := op488b7c2420 u42
  have r42 := site42 e p42
  have p43 : At a u43 151 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.rip + 5 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let u44 := op4801fb u43
  have r43 := site43 e p43
  have p44 : At a u44 154 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change u43.rip + 3 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have spNext : u42.regs.rsp = frameBase (buffers a) := c.sp
  have run := r41.append (r42.append (r43))
  refine ⟨u44,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,?_,h.packet,h.output,h.stop,q.state.reading.cursor,val41,q.state.result⟩,p44⟩
  · simpa [observe,locateLog,List.cons_append,List.nil_append,p41.pc,p42.pc,p43.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,spNext,BitVec.add_zero,Bool.false_eq_true,if_false] using run
  · change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+32) = _
    rw [h.state,val42]

end Quic.FrameNewCid.X86_64
