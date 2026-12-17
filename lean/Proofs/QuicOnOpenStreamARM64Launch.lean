import Proofs.QuicOnOpenStreamARM64Stage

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

structure CreationReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  staged : Staged os.profile a.b a.x (bytes s.mem)
  pc : s.pc = a.b.create
  link : reg s 30 = a.b.entry + 100
  state : reg s 0 = a.b.state
  request : reg s 1 = a.b.request os.profile

def createLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, []⟩]

theorem create_scope (e : Loaded load a) : Scoped os.profile a.b (createLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_create (e : Loaded load a) (c : Control a (original a) s)
    (staged : Staged os.profile a.b a.x (bytes s.mem))
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 96)
    (state : reg s 0 = a.b.state) (request : reg s 1 = a.b.request os.profile) :
    ∃ t, Runs a (createLog a.b) s t ∧ CreationReady a t := by
  let t := op97ffff28 s
  refine ⟨t,site24 e (c.atPC pc),⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,staged,?_,?_,state,request⟩
  · change s.pc + (-864) = _
    rw [pc]
    exact create_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

theorem creation_launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72)
    (first : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b ++ createLog a.b) s t ∧ CreationReady a t := by
  obtain ⟨u,path,ctl,staged,atCall,state,request⟩ := stage_request e c pc first
  obtain ⟨t,run,ready⟩ := enter_create e ctl staged atCall state request
  exact ⟨t,path.append run,ready⟩

end Quic.OnOpenStream.ARM64
