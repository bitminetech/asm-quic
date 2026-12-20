import Proofs.QuicOnEEARM64Gate

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

variable {q : Pending} {mark : Address}

def checkProtocolLog (b : Buffers) : List Event :=
  [⟨b.entry+460,4,[]⟩]

theorem checkProtocolScope (e : Loaded l a) : Scoped os.profile a.b (checkProtocolLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkProtocol (e : Loaded l a) (c : Children Arm64.State) (h : ScanAt a s 460 q mark) :
    ∃ t, Route engine os.profile a.b c ((checkProtocolLog a.b).map Observation.step) s t ∧
      ScanAt a t (if q.negotiated then 464 else 492) q mark := by
  have f := h.exit
  have p0 : s.pc = a.b.entry + 460 := f.pc
  have r0 := at_inst460 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 0 = q.negotiated := by
    rw [h.flags]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) r0 (checkProtocolScope e)
  rw [inst460,flag] at run
  cases eq : q.negotiated
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : s.pc + 32 = a.b.entry + 492 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.params⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 464 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.params⟩

def checkParametersLog (b : Buffers) : List Event :=
  [⟨b.entry+464,4,[]⟩]

theorem checkParametersScope (e : Loaded l a) : Scoped os.profile a.b (checkParametersLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkParameters (e : Loaded l a) (c : Children Arm64.State) (h : ScanAt a s 464 q mark) :
    ∃ t, Route engine os.profile a.b c ((checkParametersLog a.b).map Observation.step) s t ∧
      ScanAt a t (if q.params.isSome then 468 else 500) q mark := by
  have f := h.exit
  have p0 : s.pc = a.b.entry + 464 := f.pc
  have r0 := at_inst464 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 1 = q.params.isSome := by
    rw [h.flags]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) r0 (checkParametersScope e)
  rw [inst464,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : s.pc + 36 = a.b.entry + 500 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.params⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 468 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.params⟩

end Quic.OnEE.ARM64
