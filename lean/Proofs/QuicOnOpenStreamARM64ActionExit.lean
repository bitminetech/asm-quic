import Proofs.QuicOnOpenStreamARM64ActionReplay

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

theorem ActionExit.control (e : Loaded load a) (k : ActionReady a s) (h : ActionExit a s t) :
    Control a (bytes t.mem) t := by
  have out := e.geometry.output.2.1
  have size : argAt os.profile = 112 := by cases os <;> rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 8 at hj
    exact (h.savedBytes.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)
  have vectors : t.vregs = s.vregs := by have z := congrArg State.vregs h.keep.1; exact z
  have thread : t.tpidrEl0 = s.tpidrEl0 := by have z := congrArg State.tpidrEl0 h.keep.1; exact z
  have fpsr : t.fpsr = s.fpsr := by have z := congrArg State.fpsr h.keep.1; exact z
  have stack : t.sp = s.sp := by have z := congrArg State.sp h.keep.1; exact z
  exact ⟨h.frame,fun _ _ => rfl,spill,h.live,vectors.trans k.held.vector,
    thread.trans k.held.thread,fpsr.trans k.held.fpsr,
    ⟨(h.keep.2 18 (by decide) (by decide)).trans k.held.reserved.1,
      (h.keep.2 25 (by decide) (by decide)).trans k.held.reserved.2.1,
      (h.keep.2 26 (by decide) (by decide)).trans k.held.reserved.2.2.1,
      (h.keep.2 27 (by decide) (by decide)).trans k.held.reserved.2.2.2.1,
      (h.keep.2 28 (by decide) (by decide)).trans k.held.reserved.2.2.2.2.1,
      (h.keep.2 31 (by decide) (by decide)).trans k.held.reserved.2.2.2.2.2⟩,
    stack.trans k.held.sp,(h.keep.2 20 (by decide) (by decide)).trans k.held.state,
    (h.keep.2 21 (by decide) (by decide)).trans k.held.actions,(h.keep.2 23 (by decide) (by decide)).trans k.held.event⟩

def notificationLog (b : Buffers) (x : Input) (os : OS) :=
  ((noticeLog b ++ actionLog b).map Observation.step ++ [.action (actionTrace b x os)]) ++
    (appendTest b).map Observation.step

structure Publish (a : Invocation os) (t : State) : Prop where
  held : Control a (bytes t.mem) t
  pc : t.pc = (buffers a).entry + BitVec.ofNat 64 152
  value : reg t 0 = 0
  data : Appended os.profile a.b a.x (bytes t.mem)
  room : 24 + a.x.count + 40 ≤ a.x.capacity

theorem notify (e : Loaded load a) (no : a.x.opened = none) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 120) :
    ∃ t, Route engine os.profile a.b (children a) (notificationLog a.b a.x os) s t ∧
      (actionTrace a.b a.x os).length ≤ 31 ∧ ((¬24+a.x.count+40 ≤ a.x.capacity) ∧ Finishing a t ∨ Publish a t) := by
  obtain ⟨u,path,ctl,notice,atCall,act,arg,out⟩ := stage_notice e c pc
  obtain ⟨v,more,ready⟩ := enter_action e ctl notice atCall act arg out
  obtain ⟨z,call,bound,h⟩ := action_replay e ready
  have launch := Route.block (c := children a) (path.append more)
    ((notice_scope e).append (action_scope e))
  have value := h.value
  by_cases room : 24 + a.x.count + 40 ≤ a.x.capacity
  · have ok : Action.status a.x.notification = 0 := by
      simp [Action.status,Input.notification,Action.append,Action.listHeader,room]
    rw [ok] at value
    obtain ⟨t,test,held,same,dest,stat⟩ := appendTest_0 e (h.control e ready) h.pc value
    refine ⟨t,(launch.append call).append (.block test (appendTest_scope e)),bound,
      .inr ⟨?_,dest,stat,?_,room⟩⟩
    · rw [same]; exact held
    · rw [same]; exact h.data
  · have fail : a.x.notification = none := by
      simp [Input.notification,Action.append,Action.listHeader,room]
    rw [fail] at value
    obtain ⟨t,test,held,same,dest,stat⟩ := appendTest_1 e (h.control e ready) h.pc value
    have err := declined no room
    refine ⟨t,(launch.append call).append (.block test (appendTest_scope e)),bound,
      .inl ⟨room,?_,dest,?_,?_,?_⟩⟩
    · rw [same];exact held
    · rw [err.1];exact stat
    · rw [same,Input.ArenaAfter,no];exact h.data.state
    · rw [same,err.2]
      intro j hj
      have byte := h.data.actions j hj
      simpa [appended,fail,Action.stateByte] using byte

end Quic.OnOpenStream.ARM64
