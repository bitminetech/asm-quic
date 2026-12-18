import Proofs.QuicPeerStreamCreateBinding

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

theorem createInside (g : Geometry p b) : (b.code p).Contains (b.createRet p) := by
  rw [createResume, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply g.site (d := createOff p + p.callLength)
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

theorem lookupInside (g : Geometry p b) : (b.code p).Contains (b.lookupRet p) := by
  rw [lookupResume, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply g.site (d := lookupOff p + p.callLength)
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

theorem localInside (g : Geometry p b) : inside (b.stack p) (b.localBase p) 24 :=
  Geometry.inStack (g.slot (Geometry.local_eq b p) (by cases p <;> decide)
    (by decide) (by cases p <;> decide)).1

theorem childRoom (g : Geometry p b) :
    StreamNew.Registered.stackWritable p ≤ (b.childSP p).toNat := by
  have := g.below
  rw [g.child_nat, g.fp_nat]
  unfold writable at *
  omega

theorem innerBelow (g : Geometry p b) :
    ((b.inner p).stackRead p).base.toNat + ((b.inner p).stackRead p).size ≤ (b.fp p).toNat := by
  have h := childRoom g
  have := g.child_nat
  have := g.below
  have := g.fp_nat
  simp only [StreamNew.Registered.Buffers.stackRead,StreamNew.Registered.Buffers.stackBase,
    Buffers.inner]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold writable at *
  omega

theorem createGeometry (g : Geometry p b) :
    StreamNew.Registered.Geometry p (b.inner p) := by
  have included (r) (hr : r ∈ (b.inner p).images p) : r ∈ b.images p :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have member : b.code p ∈ b.images p := List.mem_cons_self
  have apart := List.pairwise_cons.mp g.images_apart
  have others := List.pairwise_cons.mp apart.2
  have w := localInside g
  have stk := g.innerStack
  refine ⟨⟨g.stateAlign,g.locals.2.2⟩,childRoom g,g.state,subvalid g.stack w,
    subvalid g.stack stk,fun r hr => g.executable (included r hr),?_,?_,?_,?_,others.2,?_⟩
  · exact fun x a f => g.stateApart (by simp) x a (submem w f)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|inside
    · exact fun x a f => g.stateApart (by simp) x a (submem stk f)
    · exact g.stateApart (by simp [included r inside])
  · intro r hr x a f
    rcases List.mem_cons.mp hr with rfl|inside
    · have lo : (b.localBase p).toNat ≤ x.toNat := a.1
      have hi : x.toNat < ((b.inner p).stackRead p).base.toNat +
          ((b.inner p).stackRead p).size := f.2
      have := innerBelow g
      have := g.locals.2.1
      omega
    · exact g.stackApart (included r inside) x (submem w a) f
  · exact fun r hr x a f => g.stackApart (included r hr) x (submem stk a) f
  · intro r hr hit
    rcases List.mem_cons.mp hr with rfl|hr
    · exact g.stateApart (by simp [member] : b.code p ∈ _) _ hit (createInside g)
    rcases List.mem_cons.mp hr with rfl|hr
    · exact g.stackApart member _ (submem stk hit) (createInside g)
    · exact apart.1 r (List.mem_cons_of_mem _ hr) _ (createInside g) hit

end Quic.PeerStream.Registered
