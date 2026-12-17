import Proofs.QuicOnOpenStreamARM64IDReplay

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

structure Finishing (a : Invocation os) (s : State) : Prop where
  held : Control a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 176
  status : reg s 0 = a.x.status
  state : a.x.ArenaAfter (view (bytes s.mem) a.b.state)
  actions : Mirror a.x.capacity (view (bytes s.mem) a.b.actions) a.x.actionsAfter

theorem IDExit.control {m : Bytes} (e : Loaded load a) (k : AssignReady a m s) (h : IDExit a s t) :
    Control a (bytes t.mem) t := by
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
    exact (h.savedBytes.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)
  have vectors : t.vregs = s.vregs := by have z := congrArg State.vregs h.keep.2; exact z
  have thread : t.tpidrEl0 = s.tpidrEl0 := by have z := congrArg State.tpidrEl0 h.keep.2; exact z
  have fpsr : t.fpsr = s.fpsr := by have z := congrArg State.fpsr h.keep.2; exact z
  have stack : t.sp = s.sp := by have z := congrArg State.sp h.keep.2; exact z
  exact ⟨h.frame,fun _ _ => rfl,spill,h.live,vectors.trans k.held.vector,
    thread.trans k.held.thread,fpsr.trans k.held.fpsr,
    ⟨(h.keep.1 18 (by decide)).trans k.held.reserved.1,
      (h.keep.1 25 (by decide)).trans k.held.reserved.2.1,
      (h.keep.1 26 (by decide)).trans k.held.reserved.2.2.1,
      (h.keep.1 27 (by decide)).trans k.held.reserved.2.2.2.1,
      (h.keep.1 28 (by decide)).trans k.held.reserved.2.2.2.2.1,
      (h.keep.1 31 (by decide)).trans k.held.reserved.2.2.2.2.2⟩,
    stack.trans k.held.sp,(h.keep.1 20 (by decide)).trans k.held.state,
    (h.keep.1 21 (by decide)).trans k.held.actions,(h.keep.1 23 (by decide)).trans k.held.event⟩

def skipLog (p : Buffers) : List Event :=
  [⟨p.entry + 116, 4, []⟩]

theorem skip_scope (e : Loaded load a) : Scoped os.profile a.b (skipLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skip_action {i : Nat} (e : Loaded load a) (c : Control a (bytes s.mem) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 116) (value : reg s 0 = 0)
    (opened : a.x.opened = some i) (data : IDResult a.b a.x (bytes s.mem)) :
    ∃ t, Runs a (skipLog a.b) s t ∧ Finishing a t := by
  have ok : a.x.status = 0 := by simp [Input.status,opened]
  have actions : a.x.actionsAfter = a.x.actions := by simp [Input.actionsAfter,opened]
  let t := op1400000f s
  have run := site29 e (c.atPC pc)
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,?_,?_,data.state,?_⟩
  · simp only [observe,pc] at run
    exact run
  · change s.pc + 60 = _
    rw [pc];bv_omega
  · rw [ok];exact value
  · rw [actions];exact data.actions

def successLog (b : Buffers) (x : Input) (i : Nat) (os : OS) :=
  ((idsLog b ++ assignLog b).map Observation.step ++ [.assign (idsTrace b x i os)]) ++
    (skipLog b).map Observation.step

theorem successful {i : Nat} (e : Loaded load a) (c : Control a (bytes s.mem) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 104) (off : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset)
    (h : Installed a.b a.x (bytes s.mem) i) :
    ∃ t, Route engine os.profile a.b (children a) (successLog a.b a.x i os) s t ∧
      (idsTrace a.b a.x i os).length ≤ AssignIDs.workBound a.x.streams ∧ Finishing a t := by
  obtain ⟨u,path,ctl,word,atCall,state,loc⟩ := stage_ids e c pc off
  obtain ⟨v,more,ready⟩ := enter_assign e ctl word atCall state loc
  obtain ⟨z,call,bound,ret⟩ := ids_replay e ready h
  obtain ⟨t,jump,done⟩ := skip_action e (ret.control e ready) ret.pc ret.value h.opened ret.data
  have launch := Route.block (c := children a) (path.append more) ((ids_scope e).append (assign_scope e))
  exact ⟨t,(launch.append call).append (.block jump (skip_scope e)),bound,done⟩

end Quic.OnOpenStream.ARM64
