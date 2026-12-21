import Proofs.QuicFramesOutARM64AppPair
import Proofs.QuicFramesOutARM64CryptoTest

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


noncomputable def appTrace (α : Type) (a : Invocation os) (es : AppLog) :
    List (Observation (Sum AppLog α)) :=
  (applicationSpaceLog a.b).map Observation.step ++
    if a.b.space ≠ 2 then [] else (applicationPhaseLog a.b).map Observation.step ++
      if a.b.phase ≠ 2 then [] else appBody α a es

def AppSeen (a : Invocation os) (d : AppMap os.profile) (q : Quic.FramesOut.State) (es : AppLog) :=
  if a.b.space = 2 ∧ a.b.phase = 2 then AppObserved a d q es else es = []

theorem throughApp (e : Loaded l a) (z : AppImage a d) (rest : Children Arm64.State)
    (h : Live a s 952 q) (fixed : FixedGate a.b q.app.gate)
    (unseen : ∀ i, q.app.changed i = none) :
    ∃ es t, Route engine os.profile a.b (appChildren a d rest) (appTrace rest.Log a es) s t ∧
      AppSeen a d q es ∧ Live a t 1028 (application (readRequest a.b (bytes a.initial.mem)) q) ∧
      FixedGate a.b (application (readRequest a.b (bytes a.initial.mem)) q).app.gate := by
  obtain ⟨u,path,mem,active⟩ := applicationSpace e h.1
  have first : Route engine os.profile a.b (appChildren a d rest)
      ((applicationSpaceLog a.b).map Observation.step) s u :=
    .block path (applicationSpaceScope e)
  rw [applicationEq]
  unfold appTrace AppSeen
  by_cases space : a.b.space = 2
  · simp only [ne_eq,space,not_true_eq_false,if_false,true_and] at active ⊢
    have next := h.advance mem active
    obtain ⟨m,bank,data⟩ := next.2
    obtain ⟨v,test,same,last⟩ := applicationPhase e active bank data
    have second : Route engine os.profile a.b (appChildren a d rest)
        ((applicationPhaseLog a.b).map Observation.step) u v :=
      .block test (applicationPhaseScope e)
    by_cases phase : a.b.phase = 2
    · simp only [ne_eq,phase,not_true_eq_false,if_false,if_true] at last ⊢
      obtain ⟨es,t,run,seen,live,gate⟩ := invokeApp e z rest (next.advance same last) fixed unseen ⟨space,phase⟩
      exact ⟨es,t,first.append (second.append run),seen,live,gate⟩
    · simp only [ne_eq,phase,not_false_eq_true,if_true,if_false,List.append_nil] at last ⊢
      exact ⟨[],v,first.append second,rfl,next.advance same last,fixed⟩
  · simp only [ne_eq,space,not_false_eq_true,if_true,if_false,false_and,List.append_nil] at active ⊢
    exact ⟨[],u,first,rfl,h.advance mem active,fixed⟩

end Quic.FramesOut.ARM64
