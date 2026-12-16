import Proofs.QuicStreamAckedX86LossBack
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

variable {call : StreamLoss.X86_64.Call (platform os)} {es : List RetryEvent}

def skipAdvance (p : Buffers) : Event := ⟨addr p.entry 193,2,[]⟩

theorem skipAdvance_safe (g : Geometry os.profile p) : allowed os.profile p (skipAdvance p) :=
  siteBound g 193 2 (by decide) (ops := []) (by decide) (by simp)

theorem jump_end (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : Located a s (resumeOffset .retry)) :
    ∃ t, Steps (buffers a).entry [skipAdvance (buffers a)] s t ∧ Control a t ∧
      Located a t 210 ∧ t.mem = s.mem := by
  let p := buffers a
  have step := scalarStep (s := s) 193 (by decide) (h.image e) pc h.running
    (canonical_code e) targets.add targets.advance targets.lost (by intro bad; contradiction) (.stop _)
  exact ⟨scalar p.entry s 193,step,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,rfl⟩

theorem retry_exit (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : Located a s (resumeOffset .retry)) (d : Children l)
    (out : Registered.Outcome a.input (arena a s)) :
    let p := buffers a
    ∃ t, Route a d (localLog [skipAdvance p] ++ localLog (returnTrace p)) s t ∧
      Returned a t ∧ Registered.Outcome a.input (arena a t) := by
  obtain ⟨u,jump,c,loc,mem⟩ := jump_end e targets h pc
  obtain ⟨t,steps,abi,last⟩ := return_run e targets c loc
  refine ⟨t,Route.append (.straight jump ?_) (.straight steps (return_safe e)),abi,?_⟩
  · intro ev hv
    rw [List.mem_singleton] at hv
    subst ev
    exact skipAdvance_safe e.geometry
  · unfold arena
    rw [last,mem]
    exact out

end Quic.StreamAcked.X86_64
