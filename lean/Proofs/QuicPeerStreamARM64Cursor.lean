import Proofs.QuicPeerStreamARM64Reject
import Proofs.QuicPeerStreamPrepared

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {k : Nat}

structure Cursor (a : Invocation os) (m : Bytes) (k : Nat) (s : State) extends Control a m s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 164
  bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)
  limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input)
  current : reg s 22 = BitVec.ofNat 64 k

def maskLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩]

theorem mask (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 160)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val)
    (limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input))
    (cur : reg s 22 = BitVec.ofNat 64 k) :
    ∃ t, Runs a (maskLog (buffers a)) s t ∧ Cursor a m k t := by
  have h := c.atPC (off := 160) pc
  refine ⟨op92400294 s,site40 e h,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,?_,?_,limit,cur⟩
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change reg s 20 &&& 1 = _
    rw [id,initiator_eq]

def numberLog (p : Buffers) : List Event :=
  [⟨p.entry + 164, 4, []⟩]

theorem number (e : Loaded load a) (c : Cursor a m k s) (ok : k < 2^60) :
    ∃ t, Runs a (numberLog (buffers a)) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 168 ∧
      reg t 20 = BitVec.ofNat 64 (initiator a.input) ∧ reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧
      reg t 22 = BitVec.ofNat 64 k ∧ reg t 9 = BitVec.ofNat 64 (4*k + initiator a.input) := by
  have h := c.atPC (off := 164) c.pc
  have run := site41 e h
  refine ⟨opaa160a89 s,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,?_,c.bit,c.limit,c.current,?_⟩
  · exact run
  · change s.pc + 4 = _
    rw [c.pc,BitVec.add_assoc]
    rfl
  · change reg s 20 ||| (reg s 22 <<< 2) = _
    rw [c.bit,c.current,BitVec.or_comm,streamID a.input ok]

end Quic.PeerStream.ARM64
