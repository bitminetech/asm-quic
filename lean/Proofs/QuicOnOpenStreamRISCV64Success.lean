import Proofs.QuicOnOpenStreamRISCV64IDReplay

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

structure Finishing (a : Invocation) (s : RAMMachine) : Prop where
  held : Control a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 134)
  status : HasWord s 10 (a.x.status)
  state : a.x.ArenaAfter (view (bytes a s) a.b.state)
  actions : Mirror a.x.capacity (view (bytes a s) a.b.actions) a.x.actionsAfter

theorem IDExit.control {m : Bytes} (e : Loaded load a) (k : AssignReady a m s) (h : IDExit a s t) :
    Control a (bytes a t) t := by
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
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

def skipLog (p : Buffers) : List Event :=
  [⟨p.entry + 90, 2, []⟩]

theorem skip_scope (e : Loaded load a) : Scoped .linuxRV a.b (skipLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skip_action {i : Nat} (e : Loaded load a) (c : Control a (bytes a s) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 90)) (value : HasWord s 10 (0))
    (opened : a.x.opened = some i) (data : IDResult a.b a.x (bytes a s)) :
    ∃ t, Runs a (skipLog a.b) s t ∧ Finishing a t := by
  have ok : a.x.status = 0 := by simp [Input.status,opened]
  have actions : a.x.actionsAfter = a.x.actions := by simp [Input.actionsAfter,opened]
  have br := one_jal e (c.atPC e (off := 90) pc) (by decide) (dest := 134) 44 rfl
    (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 90 s (address load.actualEntry 134)
  have q : At (a := a) load t 134 := br.2
  refine ⟨t,?_,⟨c.frame.mem q.frame rfl,c.view,c.spill,jump_keeps c.sp (by decide) (by decide),
    jump_keeps c.state (by decide) (by decide),jump_keeps c.actions (by decide) (by decide),
    jump_keeps c.event (by decide) (by decide)⟩,?_,?_,data.state,?_⟩
  · have run := br.1
    simp only [observe,e.width] at run
    rw [skipLog,e.entry]
    exact run
  · rw [e.entry];exact q.pc
  · rw [ok];exact jump_keeps value (by decide) (by decide)
  · rw [actions];exact data.actions

def successLog (b : Buffers) (x : Input) (i : Nat) :=
  ((idsLog b ++ assignLog b).map Observation.step ++ [.assign (idsTrace b x i)]) ++
    (skipLog b).map Observation.step

theorem successful {i : Nat} (e : Loaded load a) (c : Control a (bytes a s) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 78)) (off : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset)
    (h : Installed a.b a.x (bytes a s) i) :
    ∃ t, Route engine .linuxRV a.b (children a) (successLog a.b a.x i) s t ∧
      (idsTrace a.b a.x i).length ≤ AssignIDs.workBound a.x.streams ∧ Finishing a t := by
  obtain ⟨u,path,ctl,word,atCall,state,loc⟩ := stage_ids e c pc off
  obtain ⟨v,more,ready⟩ := enter_assign e ctl word atCall state loc
  obtain ⟨z,call,bound,ret⟩ := ids_replay e ready h
  obtain ⟨t,jump,done⟩ := skip_action e (ret.control e ready) ret.pc ret.value h.opened ret.data
  have launch := Route.block (c := children a) (path.append more) ((ids_scope e).append (assign_scope e))
  exact ⟨t,(launch.append call).append (.block jump (skip_scope e)),bound,done⟩

end Quic.OnOpenStream.RISCV64
