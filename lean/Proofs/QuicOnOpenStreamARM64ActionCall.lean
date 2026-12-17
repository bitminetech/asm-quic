import Proofs.QuicOnOpenStreamARM64Notice

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure ActionReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  staged : Notice os.profile a.b (bytes s.mem)
  pc : s.pc = a.b.action
  link : reg s 30 = a.b.entry + 148
  actions : reg s 0 = a.b.actions
  request : reg s 1 = a.b.appendArg os.profile
  output : reg s 2 = a.b.output os.profile

def actionLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩]

theorem action_scope (e : Loaded load a) : Scoped os.profile a.b (actionLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_action (e : Loaded load a) (c : Control a (original a) s)
    (staged : Notice os.profile a.b (bytes s.mem))
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 144)
    (actions : reg s 0 = a.b.actions) (request : reg s 1 = a.b.appendArg os.profile) (output : reg s 2 = a.b.output os.profile) :
    ∃ t, Runs a (actionLog a.b) s t ∧ ActionReady a t := by
  let t := op97ffd2f0 s
  refine ⟨t,site36 e (c.atPC pc),⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,staged,?_,?_,actions,request,output⟩
  · change s.pc + (-46144) = _
    rw [pc]
    exact action_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

end Quic.OnOpenStream.ARM64
