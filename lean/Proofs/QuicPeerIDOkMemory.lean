import Expected.QuicPeerIDOkMemory
import Proofs.QuicBytesIsReference
import Proofs.QuicReseedMemory

namespace Quic.PeerIDOk
open Quic.Baseline
export Quic.Reseed (plus)

variable {m t : View} {a b : Address} {n k : Nat}

theorem collect_same (h : ∀ i < n, t (offset a i) = m (offset b i)) :
    collect t a n = collect m b n := by
  apply List.ext_getElem
  · simp [collect]
  intro i hi _
  simp only [collect,List.getElem_map,List.getElem_range]
  rw [h i (by simpa [collect] using hi)]

theorem collect_cons (m : View) (a : Address) (n : Nat) :
    collect m a (n+1) = UInt8.ofBitVec (m a) :: collect m (a+1) n := by
  unfold collect
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def, offset, BitVec.ofNat_add]
  intro i _
  congr 1 <;> bv_omega

theorem prefixed (m : View) (a : Address) (n : Nat) :
    collect m a (n+2) = UInt8.ofBitVec (m a) :: UInt8.ofBitVec (m (a+1)) ::
      collect m (a+2) n := by
  rw [collect_cons, collect_cons,BitVec.add_assoc]
  rfl

theorem id_length (xs : List UInt8) : (peerID xs).length = idSize xs.length := by
  unfold peerID idSize
  split <;> simp

theorem compare_result (m : View) (a b : Address) (n k : Nat) :
    (Quic.BytesIs.reference m a b n k).2 =
      if collect m a n = collect m b k then 1 else 0 := by
  have correct := Quic.BytesIs.referenceCorrect m a b n k
  split
  next eq =>
    apply correct.2.1.mpr
    have lengths := congrArg List.length eq
    simp only [collect,List.length_map,List.length_range] at lengths
    refine ⟨lengths, ?_⟩
    intro i hi
    have hit := congrArg UInt8.toBitVec (congrArg (fun l : List UInt8 => l[i]!) eq)
    dsimp only at hit
    rw [getElem!_pos (collect m a n) i (by simpa [collect] using hi),
        getElem!_pos (collect m b k) i (by simpa [collect,lengths] using (show i < k by omega))] at hit
    simpa [collect,offset,Quic.Equal.address] using hit
  next ne =>
    apply correct.2.2.mpr
    rintro ⟨rfl,same⟩
    exact ne (collect_same same)

theorem checked_result (m t : View) (tls id : Address) (n k : Nat)
    (key : collect t id (idSize n) = peerID (collect m (tls+320) n))
    (peer : collect t (tls+656) k = collect m (tls+656) k) :
    (Quic.BytesIs.reference t id (tls+656) (idSize n) k).2 = result m tls n k := by
  rw [compare_result,key,peer]
  rfl

end Quic.PeerIDOk
