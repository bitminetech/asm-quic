import Proofs.QuicOnEEARM64NegotiationSites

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

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire}

def repeatALPNLog (b : Buffers) : List Event :=
  [⟨b.entry+420,4,[]⟩]

theorem repeatALPNScope (e : Loaded l a) : Scoped os.profile a.b (repeatALPNLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem repeatALPN (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 420 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((repeatALPNLog a.b).map Observation.step) s t ∧
      LoopAt a t (if q.negotiated then 484 else 424) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 420 := f.pc
  have r0 := at_inst420 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 0 = q.negotiated := by
    rw [g.flags]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) r0 (repeatALPNScope e)
  rw [inst420,flag] at run
  cases eq : q.negotiated
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 424 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 64 = a.b.entry + 484 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnEE.ARM64
