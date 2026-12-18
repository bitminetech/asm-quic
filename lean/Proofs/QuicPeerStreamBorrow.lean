import Proofs.QuicPeerStreamPrepared

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc Quic.Baseline
open Quic.StreamFree.Registered (subinside)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {p : Profile}

def adapt {p q : StreamNew.Registered.Buffers} {m : Bytes}
    (eq : p = q) (r : StreamNew.Registered.Resources m q) :
    StreamNew.Registered.Resources m p := eq.symm ▸ r

theorem adapt_layout {p q : StreamNew.Registered.Buffers} {m : Bytes}
    (eq : p = q) (r : StreamNew.Registered.Resources m q) :
    (adapt eq r).layout = r.layout := by cases eq; rfl

theorem new_live {r} (h : r ∈ (b.inner p).images p) : r ∈ b.images p :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem Geometry.createWrite (_g : Geometry p b) :
    inside (b.scratch p) ((b.inner p).stackBase p) (StreamNew.Registered.stackWritable p) := by
  have eq : (b.inner p).stackBase p = b.stackBase p := by
    simp only [Buffers.inner, StreamNew.Registered.Buffers.stackBase, Buffers.childSP,
      Buffers.fp, Buffers.stackBase, writable, BitVec.ofNat_add, BitVec.sub_sub]
  rw [eq]
  simp only [inside,Buffers.scratch,writable]
  omega

theorem Geometry.createRead (g : Geometry p b) {v n}
    (h : inside (b.inner p).stateRegion v n ∨ inside (b.inner p).offsetRegion v n ∨
      inside ((b.inner p).stackRead p) v n) :
    inside b.arena v n ∨ inside (b.stack p) v n := by
  rcases h with ram|req|stk
  · exact .inl ram
  · exact .inr (subinside (localInside g) req)
  · exact .inr (subinside g.innerStack stk)

end Quic.PeerStream.Registered
