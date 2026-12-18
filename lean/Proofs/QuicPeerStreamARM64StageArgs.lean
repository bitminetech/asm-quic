import Proofs.QuicPeerStreamARM64Tag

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

theorem idAddr (a : Invocation os) :
    frameBase (buffers a) + 104 = a.b.lookupOut os.profile := by
  unfold Buffers.lookupOut
  change _ = (buffers a).localBase os.profile + 8
  rw [← local_address]; bv_omega

theorem tagAddr (a : Invocation os) :
    frameBase (buffers a) + 112 = a.b.localBase os.profile + 16 := by
  change _ = (buffers a).localBase os.profile + 16
  rw [← local_address]; bv_omega

structure Staged (a : Invocation os) (m : Bytes) (k : Nat) (s : State) extends Control a m s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 172
  bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)
  limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input)
  current : reg s 22 = BitVec.ofNat 64 k
  prepared : Prepared os.profile a.input k (bytes s.mem)

def stageArgsLog (p : Buffers) (os : OS) : List Event :=
  [⟨p.entry + 168, 4, [(.write,p.lookupOut os.profile,16)]⟩]

theorem stageArgs (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 168)
    (bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)) (limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input))
    (cur : reg s 22 = BitVec.ofNat 64 k) (stream : reg s 9 = BitVec.ofNat 64 (4*k + initiator a.input)) :
    ∃ t, Runs a (stageArgsLog (buffers a) os) s t ∧ Staged a m k t := by
  have out := outputCell e
  have tag := tagCell e
  have p42 := c.atPC (off := 168) pc
  have ad : s.sp+104 = a.b.lookupOut os.profile := by rw [c.sp,idAddr]
  have ad' : s.sp+104+8 = a.b.localBase os.profile + 16 := by
    rw [c.sp,BitVec.add_assoc]; exact tagAddr a
  have r42 := site42 e p42 (aligned_sp e c.sp)
    (by rw [ad]; exact c.frame.write e _ _ (.inr (.inr out.write)))
    (by rw [ad']; exact c.frame.write e _ _ (.inr (.inr tag.write)))
  let u := {s with mem := s.mem.write64 (a.b.lookupOut os.profile) (BitVec.ofNat 64 (4*k + initiator a.input))}
  let v := opa906ffe9 s
  have st : v.mem = u.mem.write64 (a.b.localBase os.profile + 16) 0 := by
    unfold v u opa906ffe9
    rw [ad',ad,stream]
  obtain ⟨f1,h1⟩ := store_at e c.frame (t := u) (w := BitVec.ofNat 64 (4*k + initiator a.input)) (.inr out.write) rfl
  obtain ⟨f2,h2⟩ := store_at e f1 (.inr tag.write) st
  rw [h1] at h2
  obtain ⟨view,spill,prep⟩ := preparedStores e c h2
  refine ⟨v,?_,⟨f2,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,prep.owner⟩,
    ?_,bit,limit,cur,prep⟩
  · simp only [observe,ad] at r42
    exact r42
  · change s.pc+4 = _
    rw [pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.ARM64
