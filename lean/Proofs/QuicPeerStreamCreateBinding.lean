import Proofs.QuicPeerStreamBinding

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

theorem createSize (p : Profile) :
    (window (linkMap p).create).length ≤ (fetchImage p).length ∧
    createOff p < (window (linkMap p).create).length := by
  cases p <;> decide +kernel

theorem createBytes (p : Profile) :
    window (linkMap p).create = (fetchImage p).take (window (linkMap p).create).length := by
  cases p <;> decide +kernel

theorem Geometry.innerStack (_g : Geometry p b) :
    inside (b.stack p) ((b.inner p).stackBase p)
      (StreamNew.Registered.stackWritable p + p.stack) := by
  have eq : (b.inner p).stackBase p = b.stackBase p := by
    simp only [Buffers.inner, StreamNew.Registered.Buffers.stackBase, Buffers.childSP,
      Buffers.fp, Buffers.stackBase, writable, BitVec.ofNat_add, BitVec.sub_sub]
  rw [eq]
  simp only [inside, Buffers.stack, writable]
  omega

theorem createBinding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (grant : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamNew.Registered.callerBinding c.create (b.inner p) read exec := by
  have off : (linkMap p).create.setup.length = createOff p := by cases p <;> rfl
  have loc := createCall e r link
  have base : c.create.actualCall - BitVec.ofNat 64 (linkMap p).create.setup.length = b.entry := by
    rw [off,loc,BitVec.add_sub_cancel]
  let text := window (linkMap p).create
  have fits : inside (b.code p) b.entry text.length :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (createSize p).1 _⟩
  have pc : c.create.actualCall.toNat = b.entry.toNat + createOff p := by
    rw [loc]
    exact offset_nat g.code (w := 1) (Nat.le_trans (createSize p).2 (createSize p).1) (by decide)
  have mem : b.code p ∈ b.images p := List.mem_cons_self
  refine ⟨r.create.1.trans (by cases p <;> rfl), (linkMap p).create,createEdge p,?_⟩
  dsimp only
  rw [base]
  refine ⟨r.create.2.1, by rw [off,pc]; omega, subvalid g.code fits, ?_, ?_,
    grant _ _ fits, ?_⟩
  · intro x hx hy
    exact g.stateApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.stackApart mem x (submem g.innerStack hx) (submem fits hy)
  · have h := imageWindow (d := 0) (window := text) image (by simpa using createBytes p)
    rw [show b.entry + BitVec.ofNat 64 0 = b.entry by simp] at h
    exact h

end Quic.PeerStream.Registered
