import Proofs.QuicDetectLossARM64Gate
import Proofs.QuicDetectLossARM64ExitFrame
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def startTrace (p : Buffers) := firstTrace p ++ (locateTrace p ++ gateTrace p)

theorem start (e : Loaded l a) :
    ∃ t, Steps (buffers a).entry (startTrace (buffers a)) a.initial t ∧
      Selected a t (if 2 < a.input.x.space then 592 else 52) := by
  obtain ⟨u,prologue,ready⟩ := boot e
  obtain ⟨v,loads,located⟩ := locate_run e ready
  obtain ⟨t,test,selected⟩ := gate e located
  exact ⟨t,prologue.append (loads.append test),selected⟩

def rejectTrace (p : Buffers) := startTrace p ++ ([⟨p.entry+592,4,[]⟩] ++ returnTrace p)

/-- Invalid packet-number spaces return status 2 without reading the ring,
    writing any state byte or calling a helper. -/
theorem reject_run (e : Loaded l a)
    (bad : 2 < a.input.x.space) :
    ∃ t, Steps (buffers a).entry (rejectTrace (buffers a)) a.initial t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨s,beginning,h⟩ := start e
  rw [if_pos bad] at h
  have code : status a.input.x = 2 := if_neg (Nat.not_le.mpr bad)
  let u := scalar s 148
  have load : Steps p.entry [⟨p.entry+592,4,[]⟩] s u :=
    scalarStep (s := s) ⟨148,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop _)
  have hu : Control a u := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have nz : j ≠ 0#5 := by intro hz; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 0 2).read j = _
    simp [RegFile.read,RegFile.write,nz]
  have next : u.pc = p.entry + 596 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨t,epilogue,done,same⟩ := return_run e hu next (by rw [code];rfl)
  refine ⟨t,beginning.append (load.append epilogue),done,?_⟩
  rw [Effect,if_neg (Nat.not_le.mpr bad)]
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.ARM64
