import Proofs.QuicOnOpenStreamARM64Locator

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

structure AssignReady (a : Invocation os) (m : Bytes) (s : State) : Prop where
  held : Held a m s
  staged : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  pc : s.pc = a.b.assign
  link : reg s 30 = a.b.entry + 116
  state : reg s 0 = a.b.state
  request : reg s 1 = a.b.locator os.profile

def assignLog (p : Buffers) : List Event :=
  [⟨p.entry + 112, 4, []⟩]

theorem assign_scope (e : Loaded load a) : Scoped os.profile a.b (assignLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_assign {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (staged : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 112)
    (state : reg s 0 = a.b.state) (request : reg s 1 = a.b.locator os.profile) :
    ∃ t, Runs a (assignLog a.b) s t ∧ AssignReady a m t := by
  let t := op97ffffc4 s
  refine ⟨t,site28 e (c.atPC pc),⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,staged,?_,?_,state,request⟩
  · change s.pc + (-240) = _
    rw [pc]
    exact assign_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

end Quic.OnOpenStream.ARM64
