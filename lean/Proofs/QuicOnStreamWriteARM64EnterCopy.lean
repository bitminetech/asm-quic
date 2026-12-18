import Proofs.QuicOnStreamWriteARM64Payload

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩]

theorem copyCall_scope (e : Loaded load a) :
    Scoped os.profile a.b (copyCallLog a.b) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure CopyReady (a : Invocation os) (s : State) : Prop where
  held : Held a (initArena a) s
  active : Active a s
  offset : reg s 21 = BitVec.ofNat 64 a.x.chunk
  amount : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count)
  pc : s.pc = a.b.copy
  link : reg s 30 = a.b.entry + 192
  destination : reg s 0 = chunkPtr a.b a.x + 16
  source : reg s 1 = a.b.event + 32
  size : reg s 2 = a.b.request os.profile

theorem enter_copy (e : Loaded load a) (c : Control a (initArena a) s) (act : Active a s)
    (offset : reg s 21 = BitVec.ofNat 64 a.x.chunk) (amt : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (a.x.count))
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 188)
    (destination : reg s 0 = chunkPtr a.b a.x + 16) (source : reg s 1 = a.b.event + 32)
    (size : reg s 2 = a.b.request os.profile) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := op97ffd199 s
  refine ⟨t,site47 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,⟨act.ptr,act.count⟩,
    offset,amt,?_,?_,destination,source,size⟩
  · change s.pc + (-47516) = _
    rw [pc]
    exact copy_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

theorem to_copy (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 156) (live : Active a s)
    (value : reg s 0 = BitVec.ofNat 64 a.x.chunk) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x ++ payloadLog os a.b ++ copyCallLog a.b) s t ∧
      CopyReady a t := by
  obtain ⟨v,init,f,l,next,offset,ptr⟩ := init_chunk e c pc live value room
  obtain ⟨u,path,g,active,chunk,amt,site,dest,src,size⟩ := stage_payload e f l next offset ptr
  obtain ⟨t,call,ready⟩ := enter_copy e g active chunk amt site dest src size
  exact ⟨t,(init.append path).append call,ready⟩

end Quic.OnStreamWrite.ARM64
