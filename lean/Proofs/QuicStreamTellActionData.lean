import Proofs.QuicStreamTellCalls
import Expected.QuicStreamTellActionSpan
import Proofs.QuicStreamTellActionLink
import Proofs.QuicStreamTellRoomData

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem wordAt)

def actionArg (p : Profile) := sharedOffset p + 32
def actionOut (p : Profile) := sharedOffset p + 48

def actionKey (p : Profile) (b : Buffers) (calls : Calls p) (i : Fin 5) (count n : Nat) :
    Action.Registered.Public :=
  ⟨b.child .action,b.actions,b.capacity,cell p b (actionArg p),cell p b (actionOut p),
    childSP p b,continuation (calls (actionSite p i)),count,n⟩

structure ActionData (p : Profile) (b : Buffers) (m : Bytes) (kind : Address) (count n : Nat) : Prop where
  admitted : Action.Admitted b.capacity count ⟨kind,n⟩
  enough : 24 + count + n ≤ b.capacity
  size : (wordAt m b.actions).toNat = b.capacity
  offset : wordAt m (b.actions + 8) = 24
  used : (wordAt m (b.actions + 16)).toNat = count
  tag : wordAt m (cell p b (actionArg p)) = kind
  length : (wordAt m (cell p b (actionArg p) + 8)).toNat = n

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p} {image : List UInt8}
    {m : Bytes} {kind : Address} {count n : Nat}

theorem argFits (p : Profile) : actionArg p + 16 ≤ frame p := by cases p <;> decide
theorem outFits (p : Profile) : actionOut p + 8 ≤ frame p := by cases p <;> decide

theorem Geometry.childStack (g : Geometry p b) : inside (b.stack p) (childSP p b) p.stack := by
  have := g.below
  have a := g.fp_nat
  have c := g.stack_nat
  unfold inside childSP
  rw [g.nested_sp]
  simp only [Buffers.stack,writable,depth] at *
  omega

theorem ActionData.geometry (data : ActionData p b m kind count n) (g : Geometry p b)
    (z : ActionSpan p b image) (loc : Located l calls b) (link : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (i : Fin 5) :
    Action.Registered.Geometry p image (actionKey p b calls i count n) := by
  have arg := g.frameRead (argFits p) (by decide)
  have out := g.frameRead (outFits p) (by decide)
  have apart : b.list.Disjoint (b.stack p) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
  refine ⟨data.admitted,g.list,subvalid g.stack arg,subvalid g.stack out,subvalid g.stack g.childStack,
    z.valid,g.aligned b.actions (by simp),g.cellAligned (by cases p <;> decide) (by cases p <;> decide),
    g.cellAligned (outFits p) (by cases p <;> decide),
    fun v hv h => apart v hv (submem arg h),fun v hv h => apart v hv (submem out h),
    fun v hv h => apart v hv (submem g.childStack h),
    fun v hv h => (z.protectedData _ h).2.1 hv,?_,?_,
    fun v hv h => (z.protectedData _ h).2.2.2 (submem (g.frameWord (outFits p) (by decide)) hv),?_⟩
  · intro v h1 h2
    change (Region.mk (cell p b (actionOut p)) 8).Contains v at h1
    change (Region.mk (cell p b (actionArg p)) 16).Contains v at h2
    have f : actionArg p + 8 ≤ frame p := by cases p <;> decide
    have le : actionArg p + 16 ≤ actionOut p := by cases p <;> decide
    simp only [Region.Contains,g.cellNat (outFits p),g.cellNat f] at h1 h2
    omega
  · intro v h1 h2
    change (Region.mk (cell p b (actionOut p)) 8).Contains v at h1
    change (Region.mk (childSP p b) p.stack).Contains v at h2
    simp only [Region.Contains,g.cellNat (outFits p),childSP,g.nested_sp] at h1 h2
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  · have h := loc.resume link base g (actionSite p i)
    exact z.apart _ (submem h ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by exact Nat.succ_pos 3)⟩)

end Quic.StreamTell.Registered
