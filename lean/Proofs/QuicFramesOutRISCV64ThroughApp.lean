import Proofs.QuicFramesOutRISCV64AppPair
import Proofs.QuicFramesOutRISCV64CryptoTest

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


noncomputable def appTrace (α : Type) (a : Invocation) (es : AppLog) :
    List (Observation (Sum AppLog α)) :=
  (applicationSpaceLog a.b).map Observation.step ++
    if a.b.space ≠ 2 then [] else (applicationPhaseLog a.b).map Observation.step ++
      if a.b.phase ≠ 2 then [] else appBody α a es

def AppSeen (a : Invocation) (d : AppMap .linuxRV) (q : Quic.FramesOut.State) (es : AppLog) :=
  if a.b.space = 2 ∧ a.b.phase = 2 then AppObserved a d q es else es = []

theorem throughApp (e : Loaded l a) (z : AppImage a d) (rest : Children RAMMachine)
    (h : Live l a s 794 q) (fixed : FixedGate a.b q.app.gate)
    (unseen : ∀ i, q.app.changed i = none) :
    ∃ es t, Route engine .linuxRV a.b (appChildren a d rest) (appTrace rest.Log a es) s t ∧
      AppSeen a d q es ∧ Live l a t 854 (application (readRequest a.b (bytes a a.initial)) q) ∧
      FixedGate a.b (application (readRequest a.b (bytes a a.initial)) q).app.gate := by
  obtain ⟨u,path,mem,active⟩ := applicationSpace e h.1
  have first : Route engine .linuxRV a.b (appChildren a d rest)
      ((applicationSpaceLog a.b).map Observation.step) s u :=
    .block path (applicationSpaceScope e)
  rw [applicationEq]
  unfold appTrace AppSeen
  by_cases space : a.b.space = 2
  · simp only [ne_eq,space,not_true_eq_false,if_false,true_and] at active ⊢
    have next := h.advance mem active
    obtain ⟨m,bank,data⟩ := next.2
    obtain ⟨v,test,same,last⟩ := applicationPhase e active bank data
    have second : Route engine .linuxRV a.b (appChildren a d rest)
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

end Quic.FramesOut.RISCV64
