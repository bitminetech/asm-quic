import Proofs.QuicStreamTellEmission

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address)

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n : Nat}
    {v w : Address} {q : Request} {s : State}

theorem ListReady.atField (data : ListReady b m count n) (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ n) :
    (actionRecord b count + BitVec.ofNat 64 d).toNat = (actionRecord b count).toNat + d :=
  offset_nat (subvalid g.list (data.record g).1) fit (by decide)

theorem ListReady.putField (data : ListReady b m count n) (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ n) (em : Emission b m t count n) (w : Address) :
    Emission b m (written t (actionRecord b count + BitVec.ofNat 64 d) w) count n := by
  apply em.write g <;> rw [data.atField g fit,data.position g] <;> omega

theorem ListReady.taggedFrame (data : ListReady b m count 40) (g : Geometry p b) (q : Request) :
    Emission b m (tagged b m q count) count 40 := by
  have h1 := data.putField g (d := 16) (by decide) (data.emit g 6) q.stream
  have h2 := data.putField g (d := 24) (by decide) h1 q.connection
  exact data.putField g (d := 32) (by decide) h2 q.tag

theorem ListReady.taggedBytes (data : ListReady b m count 40) (g : Geometry p b) (q : Request) :
    byteRun (tagged b m q count) (actionRecord b count).toNat
      (Notice.encode q.stream (.opened q.connection q.tag)) := by
  have h1 := (data.header g 6).word (v := actionRecord b count + BitVec.ofNat 64 16) q.stream
    (by rw [data.atField g (by decide)]; simp)
  have h2 := h1.word (v := actionRecord b count + BitVec.ofNat 64 24) q.connection
    (by rw [data.atField g (by decide)]; simp)
  have h3 := h2.word (v := actionRecord b count + BitVec.ofNat 64 32) q.tag
    (by rw [data.atField g (by decide)]; simp)
  rw [Notice.encode,Notice.body,← List.append_assoc]
  exact h3

theorem writeStateList (g : Geometry p b) (dst : inside b.state v 8)
    (w : Address) (x : Address) (hit : b.list.Contains x) :
    written t v w x.toNat = t x.toNat := by
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
    fun h => (List.pairwise_cons.mp g.apart).1 _ (by simp) x (submem dst h) hit
  exact if_neg miss

theorem RoomSource.writeState (src : RoomSource b m q s) (g : Geometry p b)
    (dst : inside b.state v 8) (w f : Address) : RoomSource b (written m v w) q (setFlags s f) := by
  have same (x : Address) := writeStateList (t := m) g dst w x
  refine ⟨src.extent,src.packed,?_,?_,?_ ,src.bound⟩
  · rw [sameWord g.list (by simpa using g.headerRead (d := 0) (by decide)) same]
    exact src.size
  · exact (sameWord g.list (g.headerRead (d := 8) (by decide)) same).trans src.offset
  · erw [sameWord g.list (g.headerRead (d := 16) (by decide)) same]
    exact src.count

theorem ListReady.openBytes (data : ListReady b m count 40) (g : Geometry p b) (q : Request) (f : Address) :
    byteRun (opened b m q count f) (actionRecord b count).toNat
      (Notice.encode q.stream (.opened q.connection q.tag)) := by
  apply (data.taggedBytes g q).keep
  intro i h₁ h₂
  rw [Notice.encode_length,Notice.size] at h₂
  have bound : (actionRecord b count).toNat + 40 ≤ 2^64 := subvalid g.list (data.record g).1
  have eq : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hit : (Region.mk (actionRecord b count) 40).Contains (BitVec.ofNat 64 i) := by
    simp only [Region.Contains,eq];exact ⟨h₁,h₂⟩
  rw [← eq]
  exact writeStateList g (g.streamRead (d := 48) (by decide) (by decide)) _ _ (submem (data.record g).1 hit)

end Quic.StreamTell.Registered
