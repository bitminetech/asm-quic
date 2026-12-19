import Proofs.QuicAckFrameX86Guard

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def backLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 594,5,[(.read,b.fp p + 8,8),(.write,b.fp p + 8,8)]⟩,
   ⟨b.entry + 599,5,[]⟩]

theorem backStep (e : Loaded l a) (p149 : At a s 594) (q : Accum a x i (n+1) bs s) :
    ∃ t, Runs a (backLog os.profile a.b) s t ∧ At a t 418 ∧ Accum a x i n bs t := by
  have dec : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)

  let u := op48ff4c2408 s
  have r := site149 e p149
  have count := Cursor.counter e q.cursor
  obtain ⟨frame,mem⟩ := store_at e p149.frame (t := u)
    (w := BitVec.ofNat 64 n) (.inr (counterCell e).write) (by
      change s.mem.writeSize .q (s.regs.rsp+8) (s.mem.readSize .q (s.regs.rsp+8)-1) = _
      rw [count,dec,q.cursor.sp])
  have pu : At a u 599 := by
    refine ⟨?_,p149.live,frame⟩
    change s.rip + 5 = _
    rw [p149.pc,BitVec.add_assoc];rfl
  have jump : u.rip + 5 + (-186) = a.b.entry + BitVec.ofNat 64 418 := by
    rw [pu.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have d := site150 e pu (by rw [jump];exact canonicalAt e (by decide))
  have path := r.append d
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p149.pc,pu.pc,q.cursor.sp] at path
  change bytes u.mem = written (bytes s.mem) (a.b.fp os.profile + 8) (BitVec.ofNat 64 n) at mem
  unfold ope946ffffff at path
  rw [jump] at path
  refine ⟨_,path,⟨rfl,pu.live,pu.frame⟩,⟨⟨?_,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.ambient,q.cursor.r14,q.cursor.r15⟩,q.cursor.slot,?_⟩,?_,q.next⟩
  · change Saved a (bytes u.mem)
    rw [mem];exact Saved.counter e q.cursor.saved _
  · change wordAt (bytes u.mem) _ = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  · change packet _ _ (bytes u.mem) _ _
    rw [mem]
    exact q.pkt.keep (SamePacket.store e.geometry (.inr (counterCell e).write) _ _)

theorem backScope (e : Loaded l a) : Scoped os.profile a.b (backLog os.profile a.b) := by
  have len : (a.b.code os.profile).size = 628 := size os a.b
  have cell := counterCell e
  unfold backLog
  refine Scoped.cons (e.geometry.observed (d := 594) (w := 5) (by rw [len];decide) (by decide) ?_) ?_
  · intro op hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact .inr (.inr (.inr cell.read))
    · obtain rfl := List.mem_singleton.mp h
      exact .inr (.inr cell.write)
  · exact Scoped.cons (e.geometry.observed (d := 599) (w := 5) (by rw [len];decide) (by decide) noAccess) Scoped.empty

end Quic.AckFrame.X86_64
