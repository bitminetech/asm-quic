import Proofs.QuicStreamAckedARM64LossBack
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

variable {call : StreamLoss.ARM64.Call (platform os)} {es : List RetryEvent}

def skipAdvance (p : Buffers) : Event := ⟨p.entry + 212,4,[]⟩

theorem skipAdvance_safe (g : Geometry os.profile p) : allowed os.profile p (skipAdvance p) :=
  siteBound g 212 (ops := []) (by decide) (by simp)

theorem jump_end (e : Loaded l a) (h : Control a s)
    (pc : Located a s (resumeOffset .retry)) :
    ∃ t, Steps (buffers a).entry [skipAdvance (buffers a)] s t ∧ Control a t ∧
      Located a t 228 ∧ t.mem = s.mem := by
  let p := buffers a
  have loc : s.pc = p.entry + 212 := pc
  have step := scalarStep (s := s) ⟨53,by decide⟩ (h.image e) h.running loc trivial (.stop _)
  refine ⟨scalar s 53,step,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,rfl⟩
  change s.pc + 16 = _
  rw [loc,BitVec.add_assoc];rfl

theorem retry_exit (e : Loaded l a) (h : Control a s)
    (pc : Located a s (resumeOffset .retry)) (d : Children l)
    (out : Registered.Outcome a.input (arena a s)) :
    let p := buffers a
    ∃ t, Route a d (localLog [skipAdvance p] ++ localLog (returnTrace p)) s t ∧
      Returned a t ∧ Registered.Outcome a.input (arena a t) := by
  obtain ⟨u,jump,c,loc,mem⟩ := jump_end e h pc
  obtain ⟨t,steps,abi,last⟩ := return_run e c loc
  refine ⟨t,Route.append (.straight jump ?_) (.straight steps (return_safe e)),abi,?_⟩
  · intro ev hv
    rw [List.mem_singleton] at hv
    subst ev
    exact skipAdvance_safe e.geometry
  · unfold arena
    rw [last,mem]
    exact out

end Quic.StreamAcked.ARM64
