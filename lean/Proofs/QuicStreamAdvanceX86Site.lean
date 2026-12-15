import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Erase
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}


abbrev arena (a : Invocation os) (s : Cpu) := stateBytes (bytes s.mem) (buffers a)
def Located (a : Invocation os) (s : Cpu) (i : Nat) :=
  s.rip = addr (buffers a).entry i

theorem siteBound (g : Geometry os.profile p) (i : Nat) (w : Nat) {ops : List (Access × Address × Nat)}
    (bound : i + w ≤ 202) (pos : 0 < w)
    (ok : ∀ op ∈ ops, DataAllowed os.profile p op) :
    localEvent os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact localBound g (i := i) (by rw [code_size]; exact bound) pos ok

theorem stackRoom (g : Geometry os.profile p)
    (off w : Nat) (fit : off + w ≤ 48) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (frame p + BitVec.ofNat 64 off) w := by
  have valid : (p.stackWrite os.profile).Valid := by
    have r := g.stackValid
    rw [stackRead_x86] at r
    rw [stackWrite_x86]
    unfold Region.Valid at *;dsimp at *;omega
  exact inside_offset valid fit pos

theorem prologueSafe (g : Geometry os.profile p) :
    ∀ ev ∈ prologueTrace p, localEvent os.profile p ev := by
  intro ev mem
  simp only [prologueTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 4 (by decide) (by decide)
    simp
  · apply siteBound g 4 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · apply siteBound g 7 3 (by decide) (by decide)
    simp
  · apply siteBound g 10 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 8 8 (by decide) (by decide)
    exact fit
  · apply siteBound g 14 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 16 8 (by decide) (by decide)
    rw [workingStack,BitVec.add_assoc];exact fit

theorem beginCall (e : Loaded l a) (_srv : Services a d) :
    ∃ t, Segment a d (prologueTrace (buffers a)) a.initial t ∧
      Located a t 19 ∧ Control a t ∧ View (buffers a) (arena a t) (arena a a.initial) := by
  obtain ⟨path,pc,ctl⟩ := Control.prologue e
  refine ⟨_,Segment.straight path (prologueSafe e.geometry),pc,ctl,?_⟩
  obtain ⟨_,_,_,_,_,_,mem,_⟩ := prologue_run e
  apply mem.state e.geometry.stateValid
  intro v hit stack
  exact e.geometry.stateApart _ List.mem_cons_self v hit (write_is_readable_stack os _ v stack)

end Quic.StreamAdvance.X86_64
