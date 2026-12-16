import Proofs.QuicStreamAckedARM64Swap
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

noncomputable def overLog (os : OS) (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :=
  localLog (frontTrace p q.stream) ++
    if q.incoming.start ≤ f then localLog (bumpTrace p q.stream f q.incoming.stop)
    else swapLog os p q xs

theorem over_run (e : Loaded l a) (env : InsertEnv a d)
    (h : Checkpoint a s (input a).incoming 112)
    (view : View (buffers a) (arena a s) m)
    (eq : pending (input a).stream m = xs) (wf : wellFormed xs) (size : xs.length ≤ 6)
    (full : (plan xs ⟨(input a).incoming,6⟩).1 = 1) {f : Address}
    (atF : frontier (input a).stream m = f) :
    ∃ t, Route a d (overLog os (buffers a) (input a) f xs) s t ∧
      Staged a t (prepare m (input a).stream (input a).incoming) := by
  have fit := slot_fit a
  have value : readWord (arena a s) ((input a).stream + 112) = f :=
    (view.word (by omega : (input a).stream+112+8 ≤ (buffers a).extent)).trans atF
  obtain ⟨u,step,checked,same,reg⟩ := front_run e h value
  have first : Route a d _ s u := .straight step (frontSafe e.geometry fit)
  have v : View (buffers a) (arena a u) m := by rw [same];exact view
  unfold overLog
  by_cases touch : (input a).incoming.start ≤ f
  · rw [if_pos touch] at checked
    rw [if_pos touch]
    obtain ⟨t,run,back,out⟩ := bump_run e checked reg v atF
    have tail : Route a d _ u t := .straight run (bumpSafe e.geometry fit _ _)
    unfold prepare
    rw [eq,if_pos full]
    dsimp only
    rw [atF,if_pos touch]
    exact ⟨t,first.append tail,staged_none back out⟩
  · rw [if_neg touch] at checked
    rw [if_neg touch]
    obtain ⟨t,tail,out⟩ := swap_run e env checked v eq wf size full (by rw [atF]; exact touch)
    exact ⟨t,first.append tail,out⟩

end Quic.StreamAcked.ARM64
