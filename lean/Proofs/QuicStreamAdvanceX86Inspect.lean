import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86QHead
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

def inspectTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 99,5,[(.read,frame p + 16,8)]⟩,
   ⟨addr p.entry 104,4,[(.read,streamAddress p k + 72,8)]⟩,
   ⟨addr p.entry 108,3,[]⟩,
   ⟨addr p.entry 111,2,[]⟩]

theorem inspectTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ inspectTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [inspectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 99 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 16) (by decide) (by decide)))
  · apply siteBound g 104 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))
  · apply siteBound g 108 3 (by decide) (by decide)
    simp
  · apply siteBound g 111 2 (by decide) (by decide)
    simp

theorem inspectEq (p : Buffers) (k : Nat) : testTrace p k = inspectTrace p k := by
  have eq : headAddress p k = streamAddress p k + 72 := (field p k 72).symm
  unfold testTrace inspectTrace
  rw [eq,workingStack,BitVec.add_assoc];rfl

theorem inspectHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 99)
    (view : View (buffers a) (arena a s) m) {off : Nat}
    (head : readLE m (headField (streamKey a)) 8 = off) :
    ∃ t, Segment a d (inspectTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if off = 0 then 170 else 113) ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamPtr a ∧ t.regs.rdx = BitVec.ofNat 64 off := by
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

end Quic.StreamAdvance.X86_64
