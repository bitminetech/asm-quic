import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Header

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)


structure Positioned (a : Invocation os) (seq prior : Varint) (i : Nat) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  stop : reg s 1 = BitVec.ofNat 64 a.input.q.stop
  cursor : reg s 9 = BitVec.ofNat 64 i
  seq : reg s 22 = BitVec.ofNat 64 seq.val
  prior : reg s 6 = BitVec.ofNat 64 prior.val

def locateLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, [(.read, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 152, 4, [(.read, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 156, 4, []⟩]

theorem locate (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Parsed a s seq prior i) :
    ∃ t, Runs a (locateLog os a.b) s t ∧ Positioned a seq prior i t ∧
      At a t 160 := by
  have h := q.state.reading.fixed
  have c := h.base
  have p37 := q.pc
  have cell8 := e.geometry.args_fit 8 (by decide) (by decide)
  have word8 : wordAt (bytes s.mem) (a.b.staged os.profile + BitVec.ofNat 64 8) = BitVec.ofNat 64 seq.val := h.words 1 (by simp [prefixWords])
  have addr8 : s.sp + 72 = (a.b.staged os.profile + BitVec.ofNat 64 8) := by
    rw [c.sp,args_eq _ os,BitVec.add_assoc]; rfl
  have val37 : s.mem.read64 (s.sp+72) = BitVec.ofNat 64 seq.val := by
    rw [addr8]
    exact (read_word _ _ cell8.fit).trans word8
  have ok37 : s.mem.canRead (s.sp+72) 8 = true := by
    change s.mem.canRead (s.sp+72) 8 = true
    rw [addr8]
    exact c.frame.read e _ _ (.inr cell8.read)
  let u38 := opf94027f6 s
  have r37 := site37 e p37 (aligned_sp e c.sp) ok37
  have p38 : At a u38 152 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have cell0 := e.geometry.args_fit 0 (by decide) (by decide)
  have word0 : wordAt (bytes s.mem) (a.b.staged os.profile + BitVec.ofNat 64 0) = BitVec.ofNat 64 a.b.conn := h.words 0 (by simp [prefixWords])
  have addr0 : s.sp + 64 = (a.b.staged os.profile + BitVec.ofNat 64 0) := by
    rw [c.sp,args_eq _ os,BitVec.add_assoc]; rfl
  have val38 : s.mem.read64 (s.sp+64) = BitVec.ofNat 64 a.b.conn := by
    rw [addr0]
    exact (read_word _ _ cell0.fit).trans word0
  have ok38 : u38.mem.canRead (u38.sp+64) 8 = true := by
    change s.mem.canRead (s.sp+64) 8 = true
    rw [addr0]
    exact c.frame.read e _ _ (.inr cell0.read)
  let u39 := opf94023e8 u38
  have r38 := site38 e p38 (aligned_sp e c.sp) ok38
  have p39 : At a u39 156 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := op8b080273 u39
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u39.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have spNext : u38.sp = frameBase (buffers a) := c.sp
  have run := r37.append (r38.append (r39))
  refine ⟨u40,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,?_,h.packet,h.output,h.stop,q.state.reading.cursor,val37,q.state.result⟩,p40⟩
  · simpa only [observe,locateLog,List.cons_append,List.nil_append,c.sp,spNext] using run
  · change reg s 19 + s.mem.read64 (s.sp+64) = _
    rw [h.state,val38]

end Quic.FrameNewCid.ARM64
