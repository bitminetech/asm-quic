import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64QHead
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

def inspectTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 84,4,[(.read,frame p + 24,8)]⟩,
   ⟨pcAt p 88,4,[(.read,streamAddress p k + 72,8)]⟩,
   ⟨pcAt p 92,4,[]⟩]

theorem inspectTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ inspectTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [inspectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 84 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 24) (by decide) (by decide)))
  · apply siteBound g 88 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))
  · apply siteBound g 92 (by decide)
    simp

theorem inspectEq (p : Buffers) (k : Nat) : testTrace p k = inspectTrace p k := by
  have eq : headAddress p k = streamAddress p k + 72 := (field p k 72).symm
  unfold testTrace inspectTrace
  rw [eq]

theorem inspectHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 84)
    (view : View (buffers a) (arena a s) m) {off : Nat}
    (head : readLE m (headField (streamKey a)) 8 = off) :
    ∃ t, Segment a d (inspectTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if off = 0 then 164 else 96) ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧
      reg t 9 = streamPtr a ∧ reg t 10 = BitVec.ofNat 64 off := by
  let p := buffers a
  have safe := inspectTraceSafe e.geometry (tableFit a)
  have head' : readLE (arena a s) (headField (streamKey a)) 8 = off := by
    rw [← head]
    exact StreamDropRx.readLE_agree (fun i hi => view _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (streamHeadFits a)))
  obtain ⟨path,pt,ct,mt,b,w⟩ := test_head e ctl pc
  rw [inspectEq] at path
  change readLE (stateBytes (bytes s.mem) (buffers a))
    (headField (offsetWord (bytes a.initial.mem) (buffers a))) 8 = off at head'
  rw [head'] at pt w
  exact ⟨_,Segment.straight path safe,pt,ct,congrArg bytes mt,b,w⟩

end Quic.StreamAdvance.ARM64
