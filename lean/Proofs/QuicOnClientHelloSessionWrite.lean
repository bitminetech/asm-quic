import Proofs.QuicOnClientHelloSelection
import Proofs.QuicOnClientHelloRestore

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.StreamFree.Registered (wordAt written submem)

variable {p : Profile} {b : Buffers} {m t : Bytes} {i d : Nat}

theorem Geometry.writeSession (g : Geometry p b) (fit : d+8 ≤ 8176) :
    writes p b (b.tls+BitVec.ofNat 64 d) 8 :=
  .inr (.inr (.inr (g.sessionWord fit)))

theorem sessionMiss (g : Geometry p b) (fit : d+8 ≤ 8176) (w : Address) (m : Bytes)
    {v : Address} (miss : ¬ b.session.Contains v) :
    written m (b.tls+BitVec.ofNat 64 d) w v.toNat = m v.toNat := by
  have outside : ¬ (Region.mk (b.tls+BitVec.ofNat 64 d) 8).Contains v :=
    fun hit => miss (submem (g.sessionWord fit) hit)
  unfold Region.Contains at outside
  simp only [written,Quic.HeapAlloc.Write.apply,outside,if_false]

theorem sessionWordKept (g : Geometry p b) (ok : i+8 ≤ frame p)
    (same : ∀ v : Address, ¬ b.session.Contains v → t v.toNat = m v.toNat) :
    wordAt t (cell p b i) = wordAt m (cell p b i) := by
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have pos : (cell p b i + BitVec.ofNat 64 j).toNat = (cell p b i).toNat + j :=
    offset_nat (r := ⟨cell p b i,8⟩) (g.frameFit ok) (d := j) (w := 1) hj (by decide)
  have hit := offset_in g.stack (g.frameRead (d := i) ok (by decide)) hj
  rw [← pos]
  exact same _ (g.sessionStack _ hit)

theorem selectedKept (g : Geometry p b) (choice : Selection) (m : Bytes)
    (v : Address) (miss : ¬ b.session.Contains v) :
    selectedBytes b m choice v.toNat = m v.toNat :=
  (sessionMiss g (d := 640) (by decide) (lengthWord choice) _ miss).trans
    ((sessionMiss g (d := 632) (by decide) (keyWord b choice) _ miss).trans
      (sessionMiss g (d := 8) (by decide) (groupWord choice) m miss))

theorem Saved.selected {slots : List (Nat × Address)} (h : Saved p b m slots)
    (bounds : ∀ i x, (i,x) ∈ slots → i + 8 ≤ frame p) (g : Geometry p b)
    {choice : Selection} (eq : t = selectedBytes b m choice) : Saved p b t slots := by
  constructor
  intro i x mem
  rw [eq,sessionWordKept g (bounds i x mem) (selectedKept g choice m),h.value i x mem]

end Quic.OnClientHello.Registered
