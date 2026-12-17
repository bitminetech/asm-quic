import Proofs.QuicOnOpenStreamLookupGeometry
import Proofs.QuicOnOpenStreamAssignment

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p} {x : Input}

def assignKey (p : Profile) (b : Buffers) (x : Input) (i : Nat) : AssignIDs.Public :=
  ⟨b.assign, b.entry + BitVec.ofNat 64 (callOffset p .assign + p.callLength), b.childSP p,
    locator x b.state (b.locator p), x.history.server, x.history.opened,
    x.history.peerLimit.val, (i, true) :: flags x⟩

def actionKey (p : Profile) (b : Buffers) (x : Input) : Action.Registered.Public :=
  ⟨b.action,b.actions,b.capacity,b.appendArg p,b.output p,b.childSP p,
    b.entry + BitVec.ofNat 64 (callOffset p .action + p.callLength), x.count,40⟩

theorem assign_key (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (x : Input) (i : Nat) :
    AssignIDs.publicKey c.assign (b.childSP p) (locator x b.state (b.locator p)) (x.pending i) =
      assignKey p b x i := by
  have eq : AssignIDs.returnPC c.assign =
      b.entry + BitVec.ofNat 64 (callOffset p .assign + p.callLength) := resume h loc caller .assign
  unfold AssignIDs.publicKey
  rw [← loc.assign, eq]
  rfl

namespace Geometry

variable (g : Geometry p b)
include g

theorem childTop : (b.childSP p).toNat + p.stack = (b.fp p).toNat := by
  have := g.below
  have := g.fp_nat
  unfold writable at *
  rw [g.child_nat]
  omega

theorem assignGeo (ext : b.extent = x.extent) (i : Nat) :
    AssignIDs.Geometry p (assignKey p b x i) := by
  let r : Region := ⟨b.assign, AssignIDs.fetchExtent p⟩
  have mem : r ∈ remainder b p := by simp [remainder, r]
  have im : r ∈ b.images p := List.mem_cons_of_mem _ mem
  have word := inStack g.locator.1
  have stack := inStack g.nested
  have state : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  have pair : (b.code p :: remainder b p).Pairwise Region.Disjoint := g.images_apart
  refine ⟨g.executable im, subvalid g.stack stack, ?_,
    (List.pairwise_cons.mp pair).1 _ mem _ (g.resumeInside .assign)⟩
  change ([Region.mk b.state x.extent, ⟨b.locator p,8⟩, r,
    ⟨b.childSP p, p.stack⟩]).Pairwise Region.Disjoint
  rw [← ext]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_implies, implies_true]
  have top := g.childTop
  have lo := g.locator.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun v hv hit => state _ hv (submem word hit)
  · exact g.stateApart (by simp [im])
  · exact fun v hv hit => state _ hv (submem stack hit)
  · exact fun v hv hit => g.stackApart im _ (submem word hv) hit
  · intro v hv hit
    change (b.locator p).toNat ≤ v.toNat ∧ _ at hv
    change _ ∧ v.toNat < (b.childSP p).toNat + p.stack at hit
    omega
  · exact ⟨fun v hv hit => g.stackApart im v (submem stack hit) hv, trivial, .nil⟩

theorem actionGeo (v : Valid x) (cap : b.capacity = x.capacity) :
    Action.Registered.Geometry p (actionImage p) (actionKey p b x) := by
  let r : Region := ⟨b.action, (actionImage p).length⟩
  have mem : r ∈ remainder b p := by simp [remainder, r]
  have im : r ∈ b.images p := List.mem_cons_of_mem _ mem
  have arg := inStack g.arg.1
  have out := inStack g.output.1
  have stack := inStack g.nested
  have list : b.list.Disjoint (b.stack p) := g.actionsApart (by simp)
  have pair : (b.code p :: remainder b p).Pairwise Region.Disjoint := g.images_apart
  refine ⟨?_, g.actions, subvalid g.stack arg, subvalid g.stack out, subvalid g.stack stack,
    g.executable im, g.actionAlign, g.arg.2.2, g.output.2.2,
    (fun _ h k => list _ h (submem arg k)), (fun _ h k => list _ h (submem out k)),
    (fun _ h k => list _ h (submem stack k)), g.actionsApart (List.mem_cons_of_mem _ im),
    ?_, ?_, (fun _ h k => g.stackApart im _ (submem out h) k),
    (List.pairwise_cons.mp pair).1 _ mem _ (g.resumeInside .action)⟩
  · change Action.Admitted b.capacity x.count ⟨0,40⟩
    rw [cap]
    exact v.notify
  · intro z h k
    have := g.arg.2.1
    have := g.output.2.1
    have lo : (b.output p).toNat ≤ z.toNat := h.1
    have hi : z.toNat < (b.appendArg p).toNat + 16 := k.2
    omega
  · intro z h k
    have := g.childTop
    have := g.output.2.1
    have lo : (b.output p).toNat ≤ z.toNat := h.1
    have hi : z.toNat < (b.childSP p).toNat + p.stack := k.2
    omega

end Geometry

end Quic.OnOpenStream.Registered
