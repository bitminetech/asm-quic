import Expected.QuicConnTellPayload
import Proofs.QuicConnTellBranch
import Proofs.QuicConnTellRoomData
import Proofs.QuicConnTellSite

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Copy.Registered (Model Access)
open Quic.StreamFree.Registered (submem)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def copyCall (key : Bool) : Call := if key then .copyKey else .copyAddress

theorem copyIndex (key : Bool) (p : Profile) : (copyCall key).index p = copySite p key := by
  cases key <;> rfl

theorem copyKind (key : Bool) : (copyCall key).kind = .copy := by cases key <;> rfl

theorem copyTarget (key : Bool) (placed : Located l calls b) :
    (calls (copySite p key)).actualEntry = b.child .copy :=
  by rw [← copyIndex,← (copyCall key).target placed,copyKind]

theorem copyPresent (p : Profile) : used p .copy := Call.copyAddress.present p

theorem copyResume (key : Bool) (g : Geometry p b) (entry : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (links : Resolved l calls) :
    (b.code p).Contains (continuation (calls (copySite p key))) := by
  have atPC : continuation (calls (copySite p key)) =
      b.entry + BitVec.ofNat 64 ((copyCall key).next p) :=
    by rw [← copyIndex];exact (copyCall key).afterCall entry placed links
  rw [atPC]
  exact g.site ((copyCall key).coordinate p).2.2.2

theorem copyEarly {α : Type} (events : List α) (f : α → Access)
    (g : Geometry p b) (entry : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (links : Resolved l calls) (apart : (b.code p).Disjoint (copyCode p b))
    (trace : ∀ e ∈ events.map f, (Region.mk (b.child .copy) (Copy.Registered.imageSize p)).Contains e.pc) :
    ∀ e ∈ events, ∀ key, (f e).pc ≠ continuation (calls (copySite p key)) := by
  intro e he key bad
  have hit := trace _ (List.mem_map_of_mem he)
  rw [bad] at hit
  exact apart _ (copyResume key g entry placed links)
    ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem copyFacts {m : Model p} (eq : Equal (Copy.Registered.requirements m))
    {l : Load p} {s : m.Initial} (h : m.entry l s) :
    let k := m.key l s
    ∃ t, m.run l s (m.trace k) t ∧
      Copy.Copied (m.before s) (m.after t) k.dst k.src k.count ∧
      m.abi l s t ∧ m.frame l s t ∧
      (m.trace k).length ≤ m.bound k.count ∧
      ∀ e ∈ m.trace k, (Region.mk k.entry (Copy.Registered.imageSize p)).Contains e.pc := by
  have runs : Copy.Registered.Bounded m := eq.terminationAndBounds
  have out : Copy.Registered.CopyResult m := eq.referenceOutput
  have abi : Copy.Registered.Returned m := eq.callingConvention.2
  have footprint : Copy.Registered.TraceFootprint m := eq.memoryBounds
  obtain ⟨t,run⟩ := runs.1 l s h
  exact ⟨t,run,out l s t h run,(abi l s t h run).1,(abi l s t h run).2,
    runs.2 l s h,fun e he => (footprint l s h e he).1⟩


end Quic.ConnTell.Registered
