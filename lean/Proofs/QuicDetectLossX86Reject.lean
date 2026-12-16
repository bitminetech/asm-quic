import Proofs.QuicDetectLossX86Gate
import Proofs.QuicDetectLossX86ExitFrame
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def startTrace (p : Buffers) := firstTrace p ++ (locateTrace p ++ gateTrace p)

theorem start (e : Loaded l a) (targets : Targets (buffers a)) :
    ∃ t, Steps (buffers a).entry (startTrace (buffers a)) a.initial t ∧
      Selected a t (if 2 < a.input.x.space then 689 else 37) := by
  obtain ⟨u,prologue,ready⟩ := boot e targets
  obtain ⟨v,loads,located⟩ := locate_run e targets ready
  obtain ⟨t,test,selected⟩ := gate e targets located
  exact ⟨t,prologue.append (loads.append test),selected⟩

def rejectTrace (p : Buffers) := startTrace p ++ ([⟨addr p.entry 689,5,[]⟩] ++ returnTrace p)

/-- Invalid packet-number spaces return status 2 without reading the ring,
    writing any state byte or calling a helper. -/
theorem reject_run (e : Loaded l a) (targets : Targets (buffers a))
    (bad : 2 < a.input.x.space) :
    ∃ t, Steps (buffers a).entry (rejectTrace (buffers a)) a.initial t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨s,beginning,h⟩ := start e targets
  rw [if_pos bad] at h
  have code : status a.input.x = 2 := if_neg (Nat.not_le.mpr bad)
  let u := scalar p.entry s 689
  have load : Steps p.entry [⟨addr p.entry 689,5,[]⟩] s u :=
    scalarStep (s := s) 689 (by decide) (h.toControl.image e) h.pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro eq;contradiction) (.stop _)
  have hu : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,epilogue,done,same⟩ := return_run e targets hu rfl (by rw [code];rfl)
  refine ⟨t,beginning.append (load.append epilogue),done,?_⟩
  rw [Effect,if_neg (Nat.not_le.mpr bad)]
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.X86_64
