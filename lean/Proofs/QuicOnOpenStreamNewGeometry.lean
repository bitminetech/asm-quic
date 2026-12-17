import Proofs.QuicOnOpenStreamFrame
import Proofs.QuicStreamFreeRelease

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p}

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def remainder (b : Buffers) (p : Profile) :=
  [(b.connBuffers p).code p .connection, (b.connBuffers p).callee p,
    Region.mk b.assign (AssignIDs.fetchExtent p), ⟨b.action, (actionImage p).length⟩] ++
  (b.newBuffers p).images p

theorem new_mem {r} (mem : r ∈ (b.newBuffers p).images p) : r ∈ remainder b p :=
  List.mem_append_right _ mem

theorem Geometry.resumeInside (g : Geometry p b) (k : Callee) :
    (b.code p).Contains (b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength)) :=
  g.site (d := callOffset p k + p.callLength) (by
    change _ < (fetchImage p).length
    cases p <;> cases k <;> decide +kernel)

theorem Geometry.newGeo (g : Geometry p b) :
    StreamNew.Registered.Geometry p (b.newBuffers p) := by
  have below := g.below
  have sp := g.fp_nat
  have child := g.child_nat
  have req := g.request
  have endAt := g.newLow
  have low := g.stack_nat
  have arg := inStack req.1
  have stack := inStack g.newStack
  have pairs : (b.code p :: remainder b p).Pairwise Region.Disjoint := g.images_apart
  have caller : (b.code p).Contains (b.newBuffers p).ret := by
    have ok := g.resumeInside .create
    cases p <;> exact ok
  have apart : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  have dis : b.arena.Disjoint (b.code p) := g.stateApart (by simp [Buffers.images])
  have sc := g.stackApart (r := b.code p) (by simp [Buffers.images])
  have insideImage {r} (h : r ∈ (b.newBuffers p).images p) : r ∈ b.images p :=
    List.mem_cons_of_mem _ (new_mem h)
  refine ⟨⟨g.stateAlign, req.2.2⟩, ?_, g.state, subvalid g.stack arg,
    subvalid g.stack stack, fun _ h => g.executable (insideImage h),
    fun v arena off => apart v arena (submem arg off), ?_, ?_, ?_, ?_, ?_⟩
  · change StreamNew.Registered.stackWritable p ≤ (b.childSP p).toNat
    unfold writable at below
    omega
  · intro r hr v hv hit
    rcases List.mem_cons.mp hr with rfl|img
    · exact apart v hv (submem stack hit)
    · exact g.stateApart (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (insideImage img))) v hv hit
  · intro r hr v hv hit
    rcases List.mem_cons.mp hr with rfl|img
    · change (b.request p).toNat ≤ v.toNat ∧ v.toNat < (b.request p).toNat + 24 at hv
      have top : v.toNat < ((b.newBuffers p).stackBase p).toNat +
          (StreamNew.Registered.stackWritable p + p.stack) := hit.2
      unfold writable at *
      omega
    · exact g.stackApart (insideImage img) v (submem arg hv) hit
  · exact fun r hr v hv hit => g.stackApart (insideImage hr) v (submem stack hv) hit
  · exact (List.pairwise_append.mp (List.pairwise_cons.mp pairs).2).2.1
  · intro r hr hit
    rcases List.mem_cons.mp hr with rfl|hr
    · exact dis _ hit caller
    rcases List.mem_cons.mp hr with rfl|hr
    · exact sc _ (submem stack hit) caller
    · exact (List.pairwise_cons.mp pairs).1 _ (new_mem hr) _ caller hit

def text (e : Edge) := e.setup ++ e.call ++ e.resume
def start (p : Profile) := callOffset p .create - (newSite p).setup.length

theorem new_window (p : Profile) :
    let d := start p
    let e := newSite p
    let bs := text e
    d + e.setup.length = callOffset p .create ∧ d + bs.length ≤ (fetchImage p).length ∧
      0 < bs.length ∧ ((fetchImage p).drop d).take bs.length = bs := by
  cases p <;> decide +kernel

theorem Geometry.creation (g : Geometry p b) (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (im : readsImage read b.entry (fetchImage p))
    (able : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamNew.Registered.callerBinding c.create (b.newBuffers p) read exec := by
  obtain ⟨off, fit, pos, slice⟩ := new_window p
  have site : c.create.actualCall = b.entry + BitVec.ofNat 64 (callOffset p .create) :=
    actual_call h loc caller .create
  have short : (newSite p).setup.length ≤ c.create.actualCall.toNat := by
    have bound : callOffset p .create + 1 ≤ (b.code p).size := by
      change _ ≤ (fetchImage p).length
      cases p <;> decide +kernel
    rw [site]
    have eq : (b.entry + BitVec.ofNat 64 (callOffset p .create)).toNat =
        b.entry.toNat + callOffset p .create := offset_nat g.code bound (by decide)
    omega
  have base : c.create.actualCall - BitVec.ofNat 64 (newSite p).setup.length =
      b.entry + BitVec.ofNat 64 (start p) := by
    rw [site, ← off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine ⟨h.identities.2.2.1, newSite p, create_site p, h.create.2.1, short, ?_⟩
  rw [base]
  have area : inside (b.code p) (b.entry + BitVec.ofNat 64 (start p)) (text (newSite p)).length :=
    inside_offset g.code fit pos
  refine ⟨subvalid g.code area, ?_, ?_, able _ _ area,
    StreamFree.Registered.readsImage.part im fit slice⟩
  · exact fun x state hit => g.stateApart (r := b.code p) (by simp [Buffers.images]) x state
      (submem area hit)
  · exact fun x stack hit => g.stackApart (r := b.code p) (by simp [Buffers.images]) x
      (submem (inStack g.newStack) stack) (submem area hit)

end Quic.OnOpenStream.Registered
