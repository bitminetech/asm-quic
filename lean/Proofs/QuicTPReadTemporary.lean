import Proofs.QuicTPReadScratch
import Proofs.QuicTPReadRestore

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt written)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur : Address} {wire : Wire}
    {q : Pending} {slots : List (Nat × Address)} {d : Nat} {value : Address}

/-- Spill a temporary below the staged limits. The saved ABI words, seen
    mask, staged values and optional reset token survive this write. -/
theorem LoopMemory.spill (h : LoopMemory p b m t cur wire q slots) (g : Geometry p b)
    (fit : d + 8 ≤ stageOffset p) (aligned : d % 8 = 0)
    (apart : ∀ i ∈ slots.map Prod.fst, d+8 ≤ i ∨ i+8 ≤ d)
    (store : u = written t (cell p b d) value) :
    LoopMemory p b m u cur wire q slots ∧ wordAt u (cell p b d) = value := by
  have size : stageOffset p ≤ frame p := by cases p <;> decide
  have fresh : ∀ i ∈ (limitSlots (stageOffset p) q.limits ++ slots).map Prod.fst,
      d+8 ≤ i ∨ i+8 ≤ d := by
    intro i hi
    rw [List.map_append] at hi
    rcases List.mem_append.mp hi with a|a
    · left
      simp [limitSlots] at a
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · exact apart _ a
  have bank := h.words.push g (by omega) aligned fresh store
  refine ⟨⟨h.tracked,⟨bank.outside,fun i x mem => bank.value i x (.tail _ mem),
    h.words.aligned⟩,?_,h.unread⟩,bank.value d value (.head _)⟩
  intro bs tok
  rw [← h.token bs tok,store]
  unfold octets
  apply List.map_congr_left
  intro i _
  have pos : (cell p b d).toNat = (b.fp p).toNat + d :=
    offset_nat g.frameValid (d := d) (w := 8) (by change d + 8 ≤ frame p;omega) (by decide)
  have far : ¬ ((cell p b d).toNat ≤ (b.stage p).toNat + 72 + i ∧
      (b.stage p).toNat + 72 + i < (cell p b d).toNat + 8) := by
    rw [g.stage_nat,pos];omega
  simp only [written,Quic.HeapAlloc.Write.apply,far,if_false]

theorem ScratchChange.word (h : ScratchChange p b t u) (g : Geometry p b)
    (fit : d + 8 ≤ stageOffset p - 64) :
    wordAt u (cell p b d) = wordAt t (cell p b d) := by
  have size : stageOffset p ≤ frame p := by cases p <;> decide
  have valid : (Region.mk (cell p b d) 8).Valid := g.frameFit (d := d) (by omega)
  have pos : (cell p b d).toNat = (b.fp p).toNat + d :=
    offset_nat g.frameValid (d := d) (w := 8) (by change d + 8 ≤ frame p;omega) (by decide)
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have addr : (cell p b d + BitVec.ofNat 64 i).toNat = (cell p b d).toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [← addr]
  exact h _ (g.noOverlap (d := d+i) (by omega) (by omega))

end Quic.TPRead.Registered
