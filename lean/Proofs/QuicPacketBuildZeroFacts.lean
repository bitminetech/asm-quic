import Expected.QuicPacketBuildZeroCall
import Proofs.QuicPacketBuildNested
import Proofs.QuicPacketBuildBranch
import Proofs.QuicPacketBuildSite

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Zero.Registered (Model Access)
open Quic.StreamFree.Registered (submem)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem zeroTarget (placed : Located l calls b) :
    (calls (zeroSite p)).actualEntry = b.child .clear :=
  (Call.clear.target placed).symm

theorem zeroPresent (p : Profile) : used p .clear := Call.clear.present p

theorem zeroResume (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry) (placed : Located l calls b) (bound : Resolved l calls) :
    (b.code p).Contains (continuation (calls (zeroSite p))) := by
  have atPC : continuation (calls (zeroSite p)) =
      b.entry + BitVec.ofNat 64 (Call.clear.next p) :=
    Call.clear.afterCall linked placed bound
  rw [atPC]
  exact g.site (Call.clear.coordinate p).2.2.2

theorem zeroEarly {α : Type} (events : List α) (f : α → Access)
    (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry) (placed : Located l calls b) (bound : Resolved l calls) (apart : (b.code p).Disjoint (zeroCode p b))
    (trace : ∀ e ∈ events.map f, (Region.mk (b.child .clear) (Zero.Registered.imageSize p)).Contains e.pc) :
    ∀ e ∈ events, (f e).pc ≠ continuation (calls (zeroSite p)) := by
  intro e he bad
  have hit := trace _ (List.mem_map_of_mem he)
  rw [bad] at hit
  exact apart _ (zeroResume g linked placed bound)
    ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid subinside)

theorem countArea (g : Geometry p b) : inside (b.stack p) (cell p b (countSlot p)) 8 :=
  subinside (Geometry.scratchStack p b)
    (g.frameWord (off := countSlot p) (by cases p <;> decide) (by decide))

theorem zeroStack (g : Geometry p b) : inside (b.stack p) (childSP p b) p.stack := by
  have := g.below
  unfold writable depth at this
  simp only [inside,Buffers.stack,childSP,g.nested_sp,g.fp_nat,g.stack_nat,writable,depth]
  omega

theorem zeroGeometry (g : Geometry p b) (calls : Calls p) (valid : (zeroCode p b).Valid)
    (sep : b.record.Disjoint (zeroCode p b)) :
    Zero.Registered.EntryGeometry p (zeroKey p b calls) := by
  have apart : b.record.Disjoint (b.stack p) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
  exact ⟨g.record,subvalid g.stack (countArea g),subvalid g.stack (zeroStack g),valid,
    g.aligned b.packet (by simp),g.cellAlign (d := countSlot p) (by cases p <;> decide)
      (by cases p <;> decide),
    fun v hit ptr => apart v hit (submem (countArea g) ptr),
    fun v hit stk => apart v hit (submem (zeroStack g) stk),sep⟩

theorem zeroFacts {m : Model p} (eq : Equal (Zero.Registered.requirements m))
    {l : Load p} {s : m.Initial} (h : m.entry l s) :
    let k := m.key l s
    ∃ t, m.run l s (m.trace k) t ∧
      Zero.Zeroed (m.before s) (m.after t) k.dst k.count ∧
      m.abi l s t ∧ m.frame l s t ∧
      (m.trace k).length ≤ m.bound k.count ∧
      ∀ e ∈ m.trace k, (Region.mk k.entry (Zero.Registered.imageSize p)).Contains e.pc := by
  have runs : Zero.Registered.Bounded m := eq.terminationAndBounds
  have out : Zero.Registered.ZeroResult m := eq.referenceOutput
  have abi : Zero.Registered.Returned m := eq.callingConvention.2
  have footprint : Zero.Registered.TraceFootprint m := eq.memoryBounds
  obtain ⟨t,run⟩ := runs.1 l s h
  exact ⟨t,run,out l s t h run,(abi l s t h run).1,(abi l s t h run).2,
    runs.2 l s h,fun e he => (footprint l s h e he).1⟩


end Quic.PacketBuild.Registered
