import Proofs.QuicDetectLossRISCV64Gate
import Proofs.QuicDetectLossRISCV64ExitFrame
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def startTrace (p : Buffers) := firstTrace p ++ (locateTrace p ++ gateTrace p)

theorem start (e : Loaded l a) (present : Scratch a.initial) :
    ∃ t, Steps (buffers a).entry (startTrace (buffers a)) a.initial t ∧
      Selected a t (if 2 < a.input.x.space then 484 else 44) := by
  obtain ⟨u,prologue,ready⟩ := boot e present
  obtain ⟨v,loads,located⟩ := locate_run e ready
  obtain ⟨t,test,selected⟩ := gate e located
  exact ⟨t,prologue.append (loads.append test),selected⟩

def rejectTrace (p : Buffers) := startTrace p ++ ([event p 484] ++ returnTrace p)

/-- Invalid packet-number spaces return status 2 without reading the ring,
    writing any state byte or calling a helper. -/
theorem reject_run (e : Loaded l a) (present : Scratch a.initial)
    (bad : 2 < a.input.x.space) :
    ∃ t, Steps (buffers a).entry (rejectTrace (buffers a)) a.initial t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨s,beginning,h⟩ := start e present
  rw [if_pos bad] at h
  have code : status a.input.x = 2 := if_neg (Nat.not_le.mpr bad)
  have pc : At (a := a) l s 484 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 10) e pc (by decide) (by decide) (by decide) 0 rfl 2 rfl
  let u := regStep l.actualEntry 484 s 10 2
  have load : Steps p.entry [event p 484] s u := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact li.1
  have hu : Control a u :=
    ⟨regStep_keeps h.sp (by decide) (by decide) (by decide),li.2.frame,h.saved,h.writes⟩
  obtain ⟨t,epilogue,done,same⟩ := return_run e hu (by rw [buffer_entry e];exact li.2.pc)
    (by rw [code];exact word_set (by decide) _)
  refine ⟨t,beginning.append (load.append epilogue),done,?_⟩
  rw [Effect,if_neg (Nat.not_le.mpr bad)]
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.RISCV64
