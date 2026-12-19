import Proofs.QuicTPReadLoop
import Proofs.QuicTPReadSlots

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid subinside submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

/-- A decoder call may use the first 48 bytes of its private slot and
    the nested return word below the adjusted SP on x86. -/
def workspace (p : Profile) (b : Buffers) (x : Address) : Prop :=
  (Region.mk (b.slot p) 48).Contains x ∨ (Region.mk (b.stackBase p) p.stack).Contains x

def ScratchChange (p : Profile) (b : Buffers) (m t : Bytes) : Prop :=
  ∀ v : Address, ¬ workspace p b v → t v.toNat = m v.toNat

def Protected (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, d+8 ≤ stageOffset p - 64 ∨ stageOffset p - 16 ≤ d

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
  {cur : Address} {wire : Wire} {q : Pending}

theorem Geometry.workspaceInside (g : Geometry p b) {v} (w : workspace p b v) :
    (b.scratch p).Contains v := by
  rcases w with slot|ret
  · apply submem g.slotWritable
    simp only [Region.Contains] at slot ⊢
    omega
  · simp only [Region.Contains,Buffers.scratch,writable] at ret ⊢
    omega

theorem Geometry.noOverlap (g : Geometry p b) {v : Address} {d : Nat}
    (pos : v.toNat = (b.fp p).toNat + d)
    (apart : d < stageOffset p - 64 ∨ stageOffset p - 16 ≤ d) :
    ¬ workspace p b v := by
  have place := g.slot_nat
  have stage := g.stage_nat
  have stack := g.child_nat
  have sp := g.fp_nat
  have low : frame p + p.stack ≤ b.sp.toNat := g.below
  have min : 64 ≤ stageOffset p := by cases p <;> decide
  simp only [workspace,Region.Contains]
  omega

theorem ScratchChange.refl (p : Profile) (b : Buffers) (m : Bytes) : ScratchChange p b m m :=
  fun _ _ => rfl

theorem ScratchChange.trans (a : ScratchChange p b m t) (c : ScratchChange p b t u) :
    ScratchChange p b m u := fun v h => (c v h).trans (a v h)

theorem ScratchChange.write {v : Address} {n : Nat}
    (part : inside ⟨b.slot p,48⟩ v n)
    (unchanged : ∀ x : Address, ¬ (Region.mk v n).Contains x → t x.toNat = m x.toNat) :
    ScratchChange p b m t :=
  fun x h => unchanged x (fun hit => h (.inl (submem part hit)))

theorem Protected.limits (h : Protected p slots) (l : Limits) :
    Protected p (limitSlots (stageOffset p) l ++ slots) := by
  intro d mem
  rw [List.map_append] at mem
  rcases List.mem_append.mp mem with front|back
  · right
    simp [limitSlots] at front
    rcases front with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · exact h _ back

theorem Installed.transfer (h : Installed p b m t slots) (g : Geometry p b)
    (apart : Protected p slots) (change : ScratchChange p b t u) :
    Installed p b m u slots := by
  refine ⟨fun v away => (change v (fun w => away (g.workspaceInside w))).trans (h.outside v away),?_,h.aligned⟩
  intro d x mem
  rw [← h.value _ _ mem]
  obtain ⟨addr,eq,_⟩ := h.aligned _ _ mem
  have valid := subvalid g.scratch addr
  have sep := apart d (List.mem_map.mpr ⟨(d,x),mem,rfl⟩)
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have pos : (cell p b d + BitVec.ofNat 64 i).toNat = (cell p b d).toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [← pos]
  exact change _ (g.noOverlap (d := d+i) (by omega) (by omega))

theorem LoopMemory.transfer (h : LoopMemory p b m t cur wire q slots) (g : Geometry p b)
    (apart : Protected p slots) (change : ScratchChange p b t u) :
    LoopMemory p b m u cur wire q slots := by
  refine ⟨h.tracked,h.words.transfer g (apart.limits _) change,?_,h.unread⟩
  intro bs tok
  rw [← h.token bs tok]
  unfold octets
  apply List.map_congr_left
  intro i hi
  have k := List.mem_range.mp hi
  have fit : (b.stage p).toNat + 88 ≤ 2^64 := subvalid g.scratch g.stageWritable
  have pos : (b.stage p + BitVec.ofNat 64 (72+i)).toNat = (b.stage p).toNat + (72+i) :=
    Quic.Copy.address_toNat _ _ (by omega)
  rw [Nat.add_assoc,← pos]
  exact change _ (g.noOverlap (d := stageOffset p + (72+i))
    (by rw [pos,g.stage_nat,Nat.add_assoc]) (by omega))

end Quic.TPRead.Registered
