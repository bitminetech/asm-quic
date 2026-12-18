import Proofs.QuicOnStreamWriteARM64Stage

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

def allocCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩]

theorem allocCall_scope (e : Loaded load a) :
    Scoped os.profile a.b (allocCallLog a.b) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure AllocReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  active : Active a s
  slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  amount : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count)
  pc : s.pc = a.b.alloc
  link : reg s 30 = a.b.entry + 148
  state : reg s 0 = a.b.state
  request : reg s 1 = a.b.request os.profile
  output : reg s 2 = a.b.output os.profile

theorem enter_alloc (e : Loaded load a) (c : Control a (original a) s) (act : Active a s)
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) (amt : wordAt (bytes s.mem) (a.b.request os.profile) = BitVec.ofNat 64 (16 + a.x.count))
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 144)
    (state : reg s 0 = a.b.state) (request : reg s 1 = a.b.request os.profile)
    (output : reg s 2 = a.b.output os.profile) :
    ∃ t, Runs a (allocCallLog a.b) s t ∧ AllocReady a t := by
  let t := op97ffd1d4 s
  refine ⟨t,site36 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,⟨act.ptr,act.count⟩,
    slot,amt,?_,?_,state,request,output⟩
  · change s.pc + (-47280) = _
    rw [pc]
    exact alloc_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

theorem launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 124) (live : Live a s) (word : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog os a.b ++ allocCallLog a.b) s t ∧ AllocReady a t := by
  obtain ⟨u,path,f,active,slot,amt,next,state,request,output⟩ := stage_request e c pc live word
  obtain ⟨t,call,ready⟩ := enter_alloc e f active slot amt next state request output
  exact ⟨t,path.append call,ready⟩

end Quic.OnStreamWrite.ARM64
