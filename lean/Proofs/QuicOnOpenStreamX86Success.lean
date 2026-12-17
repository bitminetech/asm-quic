import Proofs.QuicOnOpenStreamX86IDReplay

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

structure Finishing (a : Invocation os) (s : Cpu) : Prop where
  held : Control a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 181
  status : s.regs.rax = a.x.status
  state : a.x.ArenaAfter (view (bytes s.mem) a.b.state)
  actions : Mirror a.x.capacity (view (bytes s.mem) a.b.actions) a.x.actionsAfter

theorem IDExit.control {m : Bytes} (e : Loaded load a) (k : AssignReady a m s) (h : IDExit a s t) :
    Control a (bytes t.mem) t := by
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have pos := saved_position e j hj
    have cell := save_cell e j hj
    exact (h.savedBytes.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)
  have event : wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
    have first : Cell os.profile a.b (frameBase a.b) := by
      have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
      rw [zero]
      exact (temp_position e (by decide) (by decide)).1
    exact (h.savedBytes.word e.geometry first (by rw [frame_eq _ os];exact Nat.le_refl _)).trans k.held.event
  have stack : t.regs.rsp = frameBase a.b := by rw [h.stack,k.sp];bv_omega
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    have eq := h.keep.2.2.2
    unfold Quic.HeapFree.X86_64.ambient
    rw [h.keep.2.1]
    have z := congrArg (fun w : Cpu => (s.flags.df,w.fsBase,w.gsBase,w.xmm,w.mxcsr,w.mmx)) eq
    exact z
  have regs (q : GPR) (ok : HeapAlloc.X86_64.preserved q) : t.regs.get q = s.regs.get q := by
    apply h.keep.1 <;> simp [HeapAlloc.X86_64.preserved] at ok <;>
      rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨h.frame,fun _ _ => rfl,spill,h.live,ambient.trans k.held.ambient,
    ⟨(regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.1,
      (regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.1,
      (regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.1,
      (regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.2⟩,
    stack,(regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.held.state,
    (regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.held.actions,
    event⟩

def skipLog (p : Buffers) : List Event :=
  [⟨p.entry + 106, 2, []⟩]

theorem skip_scope (e : Loaded load a) : Scoped os.profile a.b (skipLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skip_action {i : Nat} (e : Loaded load a) (c : Control a (bytes s.mem) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 106) (value : s.regs.rax = 0)
    (opened : a.x.opened = some i) (data : IDResult a.b a.x (bytes s.mem)) :
    ∃ t, Runs a (skipLog a.b) s t ∧ Finishing a t := by
  have ok : a.x.status = 0 := by simp [Input.status,opened]
  have actions : a.x.actionsAfter = a.x.actions := by simp [Input.actionsAfter,opened]
  let t := opeb49 s
  have canon : canonical (s.rip + 2 + 73) = true := by
    have dest : s.rip + 2 + 73 = a.b.entry + 181 := by rw [pc];unfold buffers;bv_omega
    rw [dest]
    exact (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
      e.geometry.site (d := 181) (by rw [size];decide)⟩).2
  have run := site28 e (c.atPC pc) canon
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,?_,?_,data.state,?_⟩
  · simp only [observe,pc] at run
    exact run
  · change s.rip + 2 + 73 = _
    rw [pc];bv_omega
  · rw [ok];exact value
  · rw [actions];exact data.actions

def successLog (b : Buffers) (x : Input) (i : Nat) (os : OS) :=
  ((idsLog b ++ assignLog b).map Observation.step ++ [.assign (idsTrace b x i os)]) ++
    (skipLog b).map Observation.step

theorem successful {i : Nat} (e : Loaded load a) (c : Control a (bytes s.mem) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 93) (off : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset)
    (h : Installed a.b a.x (bytes s.mem) i) :
    ∃ t, Route engine os.profile a.b (children a) (successLog a.b a.x i os) s t ∧
      (idsTrace a.b a.x i os).length ≤ AssignIDs.workBound a.x.streams ∧ Finishing a t := by
  obtain ⟨u,path,ctl,word,atCall,state,loc⟩ := stage_ids e c pc off
  obtain ⟨v,more,ready⟩ := enter_assign e ctl word atCall state loc
  obtain ⟨z,call,bound,ret⟩ := ids_replay e ready h
  obtain ⟨t,jump,done⟩ := skip_action e (ret.control e ready) ret.pc ret.value h.opened ret.data
  have launch := Route.block (c := children a) (path.append more) ((ids_scope e).append (assign_scope e))
  exact ⟨t,(launch.append call).append (.block jump (skip_scope e)),bound,done⟩

end Quic.OnOpenStream.X86_64
