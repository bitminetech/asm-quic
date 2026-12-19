import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Total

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

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

structure Ready (a : Invocation os) (seq prior i n : Nat) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.b.conn
  src : reg s 20 = relativeAddress a.b.packet (i+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (i+1+n+16)
  seq : reg s 22 = BitVec.ofNat 64 seq
  prior : reg s 6 = BitVec.ofNat 64 prior
  len : reg s 3 = BitVec.ofNat 64 n

def readyLog (p : Buffers) : List Event :=
  [⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩]

theorem ready (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (q : Counted a seq prior i n s) (p54 : At a s 216) :
    ∃ t, Runs a (readyLog a.b) s t ∧ Ready a seq.val prior.val i n t ∧
      At a t 224 := by
  have c := q.base
  have nextPos : BitVec.ofNat 64 (n+16) + BitVec.ofNat 64 (i+1) =
      BitVec.ofNat 64 (i+1+n+16) := by
    rw [← BitVec.ofNat_add, show n+16+(i+1) = i+1+n+16 by omega]
  let u55 := op8b090021 s
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change s.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op8b090294 u55
  have r55 := site55 e p55
  have p56 : At a u56 224 := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have run := r54.append (r55)
  refine ⟨u56,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,?_,q.output,?_,q.seq,q.prior,q.len⟩,p56⟩
  · simpa only [observe,readyLog,List.cons_append,List.nil_append] using run
  · change reg s 20 + reg s 9 = _
    rw [q.packet,q.cursor]; rfl
  · change reg s 1 + reg s 9 = _
    rw [q.need,q.cursor]; exact nextPos

end Quic.FrameNewCid.ARM64
