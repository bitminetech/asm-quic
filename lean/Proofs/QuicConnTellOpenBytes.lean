import Proofs.QuicConnTellEmission

namespace Quic.ConnTell.Registered
open Quic.StreamTell (Notice)
open Quic.StreamTell.Registered (byteRun leByte writtenBytes)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address)

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n : Nat}
    {v w : Address} {q : Request}

theorem ListReady.atField (data : ListReady b m count n) (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ n) :
    (actionRecord b count + BitVec.ofNat 64 d).toNat = (actionRecord b count).toNat + d :=
  offset_nat (subvalid g.list (data.recordRoom g).span) fit (by decide)

theorem ListReady.putField (data : ListReady b m count n) (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ n) (em : Emission b m t count n) (w : Address) :
    Emission b m (written t (actionRecord b count + BitVec.ofNat 64 d) w) count n := by
  apply em.write g <;> rw [data.atField g fit,data.position g] <;> omega

theorem writeStateList (g : Geometry p b) (dst : inside b.state v 8)
    (w : Address) (x : Address) (hit : b.list.Contains x) :
    written t v w x.toNat = t x.toNat := by
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
    fun h => (List.pairwise_cons.mp g.apart).1 _ (by simp) x (submem dst h) hit
  exact if_neg miss

end Quic.ConnTell.Registered
