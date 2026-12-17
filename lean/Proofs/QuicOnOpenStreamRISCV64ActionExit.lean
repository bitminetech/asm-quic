import Proofs.QuicOnOpenStreamRISCV64ActionReplay

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem ActionExit.control (e : Loaded load a) (k : ActionReady a s) (h : ActionExit a s t) :
    Control a (bytes a t) t := by
  have out := e.geometry.output.2.1
  have size : argAt .linuxRV = 128 := by rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 10 at hj
    exact (h.savedBytes.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)

  refine ⟨h.frame,fun _ _ => rfl,spill,?_,?_,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase a.b)
    rw [← h.keep _ (by simp [ScratchRegister])]
    exact k.held.sp
  · change t.regs.get? .x18 = some (a.b.state)
    rw [← h.keep _ (by simp [ScratchRegister])]
    exact k.held.state
  · change t.regs.get? .x19 = some (a.b.actions)
    rw [← h.keep _ (by simp [ScratchRegister])]
    exact k.held.actions
  · change t.regs.get? .x21 = some (a.b.event)
    rw [← h.keep _ (by simp [ScratchRegister])]
    exact k.held.event

def notificationLog (b : Buffers) (x : Input) :=
  ((noticeLog b ++ actionLog b).map Observation.step ++ [.action (actionTrace b x)]) ++
    (appendTest b).map Observation.step

structure Publish (a : Invocation) (t : RAMMachine) : Prop where
  held : Control a (bytes a t) t
  pc : t.regs.get? .PC = some (address (buffers a).entry 114)
  value : HasWord t 10 (0)
  data : Appended .linuxRV a.b a.x (bytes a t)
  room : 24 + a.x.count + 40 ≤ a.x.capacity

theorem notify (e : Loaded load a) (no : a.x.opened = none) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 92)) :
    ∃ t, Route engine .linuxRV a.b (children a) (notificationLog a.b a.x) s t ∧
      (actionTrace a.b a.x).length ≤ 31 ∧ ((¬24+a.x.count+40 ≤ a.x.capacity) ∧ Finishing a t ∨ Publish a t) := by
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
    · rw [bytes_mem_congr (a := a) (s := t) (t := z) same]; exact held
    · rw [bytes_mem_congr (a := a) (s := t) (t := z) same]; exact h.data
  · have fail : a.x.notification = none := by
      simp [Input.notification,Action.append,Action.listHeader,room]
    rw [fail] at value
    obtain ⟨t,test,held,same,dest,stat⟩ := appendTest_1 e (h.control e ready) h.pc value
    have err := declined no room
    refine ⟨t,(launch.append call).append (.block test (appendTest_scope e)),bound,
      .inl ⟨room,?_,dest,?_,?_,?_⟩⟩
    · rw [bytes_mem_congr (a := a) (s := t) (t := z) same];exact held
    · rw [err.1];exact stat
    · rw [bytes_mem_congr (a := a) (s := t) (t := z) same,Input.ArenaAfter,no];exact h.data.state
    · rw [bytes_mem_congr (a := a) (s := t) (t := z) same,err.2]
      intro j hj
      have byte := h.data.actions j hj
      simpa [appended,fail,Action.stateByte] using byte

end Quic.OnOpenStream.RISCV64
