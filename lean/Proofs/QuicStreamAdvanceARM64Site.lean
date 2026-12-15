import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Erase
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}


abbrev arena (a : Invocation os) (s : State) := stateBytes (bytes s.mem) (buffers a)
def Located (a : Invocation os) (s : State) (i : Nat) :=
  s.pc = pcAt (buffers a) i

theorem siteBound (g : Geometry os.profile p) (i : Nat) {ops : List (Access × Address × Nat)}
    (bound : i + 4 ≤ 212)
    (ok : ∀ op ∈ ops, DataAllowed os.profile p op) :
    localEvent os.profile p ⟨pcAt p i,4,ops⟩ := by
  exact localBound g (i := i) (by rw [code_size]; exact bound) (by decide : 0 < 4) ok

theorem stackRoom (g : Geometry os.profile p)
    (off w : Nat) (fit : off + w ≤ 48) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (frame p + BitVec.ofNat 64 off) w := by
  have valid : (p.stackWrite os.profile).Valid := by
    have r := g.stackValid
    rwa [stackWrite_arm,← stackRead_arm]
  exact inside_offset valid fit pos

theorem prologueSafe (g : Geometry os.profile p) :
    ∀ ev ∈ prologueTrace p, localEvent os.profile p ev := by
  intro ev mem
  simp only [prologueTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 0 16 (by decide) (by decide)
    simpa using fit
  · apply siteBound g 4 (by decide)
    simp
  · apply siteBound g 8 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · apply siteBound g 12 (by decide)
    simp
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 16 16 (by decide) (by decide)
    exact fit

theorem beginCall (e : Loaded l a) (_srv : Services a d) :
    ∃ t, Segment a d (prologueTrace (buffers a)) a.initial t ∧
      Located a t 20 ∧ Control a t ∧ View (buffers a) (arena a t) (arena a a.initial) := by
  obtain ⟨path,pc,ctl⟩ := Control.prologue e
  refine ⟨_,Segment.straight path (prologueSafe e.geometry),pc,ctl,?_⟩
  obtain ⟨_,_,_,_,_,_,_,mem,_⟩ := prologue_run e
  apply mem.state e.geometry.stateValid
  intro v hit stack
  exact e.geometry.stateApart _ List.mem_cons_self v hit stack

end Quic.StreamAdvance.ARM64
