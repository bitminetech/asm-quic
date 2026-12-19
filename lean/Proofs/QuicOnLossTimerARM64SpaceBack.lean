import Proofs.QuicOnLossTimerARM64SpaceSaved
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

structure Anchored (a : Invocation os) (s : State) : Prop where
  bank : Saved a (bytes s.mem)
  view : View a.b (bytes s.mem) (original a)
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28


def Across (s t : State) :=
  reg t 20 = reg s 20 ∧
  reg t 21 = reg s 21 ∧
  reg t 22 = reg s 22 ∧
  reg t 23 = reg s 23

def afterLookup (os : OS) (k : Lookup) := callOffset os.profile k.index + os.profile.callLength

structure SpaceBack (a : Invocation os) (k : Lookup) (x : Address) (s t : State) : Prop where
  ready : Ready a t (afterLookup os k)
  keeps : Across s t
  result : wordAt (bytes t.mem) (a.b.pnOutput os.profile) = Space.Registered.result x

theorem SpaceEvidence.back (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) (c : Anchored a s) : SpaceBack a k x s t := by
  obtain ⟨f,bank,view,result⟩ := ev.restore e h c.bank c.view
  refine ⟨⟨⟨⟨ev.pc,ev.live,f⟩,?_,bank,?_,?_,?_,?_,?_,?_,?_,?_⟩,view,?_,?_⟩,?_,result⟩
  · rw [ev.sp,h.sp,frame_eq _ os]
  · exact (congrArg State.vregs ev.ambient).trans c.vector
  · exact (congrArg State.tpidrEl0 ev.ambient).trans c.thread
  · exact (congrArg State.fpsr ev.ambient).trans c.fpsr
  · exact ⟨(ev.keeps 18 (by decide) (by decide)).trans c.reserved.1,rfl⟩
  · exact (ev.keeps 25 (by decide) (by decide)).trans c.x25
  · exact (ev.keeps 26 (by decide) (by decide)).trans c.x26
  · exact (ev.keeps 27 (by decide) (by decide)).trans c.x27
  · exact (ev.keeps 28 (by decide) (by decide)).trans c.x28
  · exact (ev.keeps 24 (by decide) (by decide)).trans c.state
  · exact (ev.keeps 19 (by decide) (by decide)).trans c.conn
  · exact ⟨ev.keeps 20 (by decide) (by decide),ev.keeps 21 (by decide) (by decide),ev.keeps 22 (by decide) (by decide),ev.keeps 23 (by decide) (by decide)⟩

theorem SpaceStart.invoke (h : SpaceStart a k x s) (e : Loaded load a)
    (z : SpaceEnv a) (c : Anchored a s) :
    ∃ t, SpaceRun (a.calls k.index) s (pnTrace a k) t ∧
      SpaceBack a k x s t ∧ (pnTrace a k).length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a.b k os.profile) := by
  obtain ⟨es,t,run,ev,rflTrace,len,foot⟩ := h.evidence e z
  subst es
  exact ⟨t,run,ev.back e h c,len,foot⟩

end Quic.OnLossTimer.ARM64
