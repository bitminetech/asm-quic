import Proofs.QuicOnOpenStreamX86ActionReplay

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem ActionExit.control (e : Loaded load a) (k : ActionReady a s) (h : ActionExit a s t) :
    Control a (bytes t.mem) t := by
  have out := e.geometry.output.2.1
  have size : argAt os.profile = 32 := by cases os <;> rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 2 at hj
    exact (h.savedBytes.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)
  have event : wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
    have first : Cell os.profile a.b (frameBase a.b) := by
      have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
      rw [zero]
      exact (temp_position e (by decide) (by decide)).1
    exact (h.savedBytes.word e.geometry first (by rw [frame_eq _ os];omega)).trans k.held.event
  have stack : t.regs.rsp = frameBase a.b := by rw [h.stack,k.sp];bv_omega
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    have eq := h.keep.1
    unfold Quic.HeapFree.X86_64.ambient
    rw [h.keep.2]
    have z := congrArg (fun w : Cpu => (s.flags.df,w.fsBase,w.gsBase,w.xmm,w.mxcsr,w.mmx)) eq
    exact z
  have regs (q : GPR) (ok : HeapAlloc.X86_64.preserved q) : t.regs.get q = s.regs.get q := by
    have eq := congrArg (fun u : Cpu => u.regs.get q) h.keep.1
    simp [HeapAlloc.X86_64.preserved] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> exact eq
  exact ⟨h.frame,fun _ _ => rfl,spill,h.live,ambient.trans k.held.ambient,
    ⟨(regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.1,
      (regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.1,
      (regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.1,
      (regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.2⟩,
    stack,(regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.held.state,
    (regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.held.actions,
    event⟩

def notificationLog (b : Buffers) (x : Input) (os : OS) :=
  ((noticeLog b ++ actionLog b).map Observation.step ++ [.action (actionTrace b x os)]) ++
    (appendTest b).map Observation.step

structure Publish (a : Invocation os) (t : Cpu) : Prop where
  held : Control a (bytes t.mem) t
  pc : t.rip = (buffers a).entry + BitVec.ofNat 64 151
  value : t.regs.rax = 0
  data : Appended os.profile a.b a.x (bytes t.mem)
  room : 24 + a.x.count + 40 ≤ a.x.capacity

theorem notify (e : Loaded load a) (no : a.x.opened = none) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 108) :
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

end Quic.OnOpenStream.X86_64
