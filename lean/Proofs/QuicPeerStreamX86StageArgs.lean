import Proofs.QuicPeerStreamX86Tag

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

theorem idAddr (a : Invocation os) :
    frameBase (buffers a) + 8 = a.b.lookupOut os.profile := by
  unfold Buffers.lookupOut
  change _ = (buffers a).localBase os.profile + 8
  rw [← local_address]; bv_omega

theorem tagAddr (a : Invocation os) :
    frameBase (buffers a) + 16 = a.b.localBase os.profile + 16 := by
  change _ = (buffers a).localBase os.profile + 16
  rw [← local_address]; bv_omega

structure Staged (a : Invocation os) (m : Bytes) (k : Nat) (s : Cpu) extends Control a m s where
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 159
  bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)
  limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)
  current : s.regs.r14 = BitVec.ofNat 64 k
  prepared : Prepared os.profile a.input k (bytes s.mem)

def stageArgsLog (p : Buffers) (os : OS) : List Event :=
  [⟨p.entry + 145, 5, [(.write,p.lookupOut os.profile,8)]⟩,
   ⟨p.entry + 150, 9, [(.write,p.localBase os.profile + 16,8)]⟩]

theorem stageArgs (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 145)
    (bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input))
    (cur : s.regs.r14 = BitVec.ofNat 64 k) (stream : s.regs.rax = BitVec.ofNat 64 (4*k + initiator a.input)) :
    ∃ t, Runs a (stageArgsLog (buffers a) os) s t ∧ Staged a m k t := by
  have out := outputCell e
  have tag := tagCell e
  have p41 := c.atPC (off := 145) pc
  have r41 := site41 e p41
  let u := op4889442408 s
  have st : u.mem = s.mem.writeSize .q (a.b.lookupOut os.profile) (BitVec.ofNat 64 (4*k + initiator a.input)) := by
    unfold u op4889442408
    rw [c.sp,idAddr,stream]
  obtain ⟨f1,h1⟩ := store_at e c.frame (.inr out.write) st
  have p42 : At a u 150 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [pc,BitVec.add_assoc]; rfl
  have r42 := site42 e p42
  let v := op48c744241000000000 u
  have sp : u.regs.rsp = frameBase (buffers a) := c.sp
  have st' : v.mem = u.mem.writeSize .q (a.b.localBase os.profile + 16) 0 := by
    unfold v op48c744241000000000
    rw [sp,tagAddr]
  obtain ⟨f2,h2⟩ := store_at e f1 (.inr tag.write) st'
  rw [h1] at h2
  obtain ⟨view,spill,prep⟩ := preparedStores e c h2
  refine ⟨v,?_,⟨f2,view,spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,prep.owner⟩,
    ?_,bit,limit,cur,prep⟩
  · have run := r41.append r42
    simp only [observe,p41.pc,p42.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,
      Regs.get,Size.bytes,c.sp,sp,idAddr,tagAddr,Bool.false_eq_true,if_false,
      show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _] at run
    exact run
  · change u.rip+9 = _
    rw [p42.pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.X86_64
