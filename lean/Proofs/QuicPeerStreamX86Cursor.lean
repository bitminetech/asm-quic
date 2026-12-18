import Proofs.QuicPeerStreamX86Reject
import Proofs.QuicPeerStreamPrepared

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {k : Nat}

structure Cursor (a : Invocation os) (m : Bytes) (k : Nat) (s : Cpu) extends Control a m s where
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 140
  bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)
  limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)
  current : s.regs.r14 = BitVec.ofNat 64 k

def maskLog (_ : Buffers) : List Event := []

theorem mask (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 140)
    (id : s.regs.rbp = BitVec.ofNat 64 (initiator a.input))
    (limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input))
    (cur : s.regs.r14 = BitVec.ofNat 64 k) :
    ∃ t, Runs a (maskLog (buffers a)) s t ∧ Cursor a m k t := by
  exact ⟨s,.nil _,c,pc,id,limit,cur⟩

def numberLog (p : Buffers) : List Event :=
  [⟨p.entry + 140, 5, []⟩]

theorem number (e : Loaded load a) (c : Cursor a m k s) (ok : k < 2^60) :
    ∃ t, Runs a (numberLog (buffers a)) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 145 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧ t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧
      t.regs.r14 = BitVec.ofNat 64 k ∧ t.regs.rax = BitVec.ofNat 64 (4*k + initiator a.input) := by
  have h := c.atPC (off := 140) c.pc
  have run := site40 e h
  refine ⟨op4a8d44b500 s,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,?_,c.bit,c.limit,c.current,?_⟩
  · simp only [observe,c.pc] at run; exact run
  · change s.rip + 5 = _
    rw [c.pc,BitVec.add_assoc]
    rfl
  · change s.regs.rbp + s.regs.r14 * 4 = _
    rw [c.bit,c.current,BitVec.add_comm,BitVec.mul_comm,BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl

end Quic.PeerStream.X86_64
