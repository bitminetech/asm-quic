import Proofs.QuicOnStreamWriteX86Payload

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 210, 5, [(.write,frameBase p - 8,8)]⟩]

theorem copyCall_scope (e : Loaded load a) :
    Scoped os.profile a.b (copyCallLog a.b) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

structure CopyReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (initArena a) s
  active : Active a s
  offset : s.regs.r12 = BitVec.ofNat 64 a.x.chunk
  amount : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count)
  pc : s.rip = a.b.copy
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 215
  destination : s.regs.rdi = chunkPtr a.b a.x + 16
  source : s.regs.rsi = a.b.event + 32
  size : s.regs.rdx = a.b.request os.profile
  sp : s.regs.rsp = frameBase a.b - 8

theorem enter_copy (e : Loaded load a) (c : Control a (initArena a) s) (act : Active a s)
    (offset : s.regs.r12 = BitVec.ofNat 64 a.x.chunk) (amt : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count))
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 210)
    (destination : s.regs.rdi = chunkPtr a.b a.x + 16) (source : s.regs.rsi = a.b.event + 32)
    (size : s.regs.rdx = a.b.request os.profile) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := ope80944ffff s
  have target : s.rip + 5 + (-48119) = a.b.copy := by rw [pc]; exact copy_target e
  have run := site50 e (c.atPC pc) (by rw [target]; exact copy_canonical e)
  obtain ⟨frame,view,spill,event,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  have below := (nested_cell e).2
  rw [frame_eq _ os] at below
  unfold buffers at below
  have req := e.geometry.request.2.1
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,event⟩,
    ⟨act.ptr,act.count⟩,offset,?_,target,?_,destination,source,size,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [mem,wordPreserved _ _ _ _ (by rw [frame_eq _ os]; unfold buffers; omega)]
    exact amt
  · rw [link,pc,BitVec.add_assoc]
    rfl

theorem to_copy (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 169) (live : Active a s)
    (value : s.regs.rax = BitVec.ofNat 64 a.x.chunk) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x ++ payloadLog os a.b ++ copyCallLog a.b) s t ∧
      CopyReady a t := by
  obtain ⟨v,init,f,l,next,offset,ptr⟩ := init_chunk e c pc live value room
  obtain ⟨u,path,g,active,chunk,amt,site,dest,src,size⟩ := stage_payload e f l next offset ptr
  obtain ⟨t,call,ready⟩ := enter_copy e g active chunk amt site dest src size
  exact ⟨t,(init.append path).append call,ready⟩

end Quic.OnStreamWrite.X86_64
