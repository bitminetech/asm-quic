import Proofs.QuicOnEEARM64MarkSites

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
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def duplicateLog (b : Buffers) : List Event :=
  [⟨b.entry+440,4,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped os.profile a.b (duplicateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure MarkAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : reg s 0 = cur
  last : reg s 25 = endOf cur payload

theorem duplicate (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 440 cur payload xs q mark 57) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog a.b).map Observation.step) s t ∧
      MarkAt a t (if q.params.isSome then 484 else 444) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 440 := f.pc
  have r0 := at_inst440 e f.frame f.live p0
  have flag : (reg s 23).getLsbD 1 = q.params.isSome := by
    rw [g.flags]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) r0 (duplicateScope e)
  rw [inst440,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 4 = a.b.entry + 444 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : s.pc + 44 = a.b.entry + 484 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩

end Quic.OnEE.ARM64
