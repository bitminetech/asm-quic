import Proofs.QuicSendVNMemory

namespace Quic.SendVN
open Quic.Baseline

variable {x : Input} {m t : View} {rd wr : Words} {p : Pointers}
variable {a : Address} {random : UInt8}

structure Fields (t : View) (a : Address) (x : Input) (b : UInt8) : Prop where
  size : collect t a 8 = word (request x).size
  kind : collect t (offset a 8) 8 = word 1
  socketAndAddress : collect t (offset a 16) 40 = x.route
  count : collect t (offset a 56) 8 = word (packetSize x.dcid.length x.scid.length)
  payload : collect t (offset a 64) (packetSize x.dcid.length x.scid.length) = packet x.dcid x.scid b
  padding : ∀ i, 64 + packetSize x.dcid.length x.scid.length ≤ i → i < (request x).size →
    t (offset a i) = 0

theorem Fields.bytes (h : Fields t a x random) (valid : Admitted x) :
    collect t a (request x).size = action x random := by
  let n := packetSize x.dcid.length x.scid.length
  have fit : 64+n ≤ (request x).size := (size_bounds valid).2.2.2.1
  have rest : collect t (offset a (64+n)) ((request x).size-(64+n)) =
      List.replicate ((request x).size-(64+n)) 0 := by
    apply zeros
    intro i hi
    rw [plus]
    exact h.padding _ (by unfold n;omega) (by omega)
  have pieces := join t a (64+n) ((request x).size-(64+n))
  rw [Nat.add_sub_of_le fit, rest,join _ _ 64 n,join _ _ 56 8,join _ _ 16 40,join _ _ 8 8,
      h.size,h.kind,h.socketAndAddress,h.count,h.payload] at pieces
  simp only [action,packet_length]
  exact pieces

theorem committed {free : Address → Prop}
    (valid : Admitted (inputs m rd p)) (fit : Fits (inputs m rd p))
    (counter : wr (p.node+256) = rd (p.node+256)+1)
    (count : wr ((layout rd p).actions+16) =
      BitVec.ofNat 64 ((layout rd p).count + actionSize (layout rd p).d (layout rd p).s))
    (fields : Fields t (layout rd p).slot (inputs m rd p)
      ((Quic.Random.draw (collect m (p.node+224) 32) (rd (p.node+256)) 1).1.headD 0))
    (kept : ∀ a, free a → Outside a (p.node+256) 8 → Outside a ((layout rd p).actions+16) 8 →
      Outside a (layout rd p).slot (actionSize (layout rd p).d (layout rd p).s) → t a = m a) :
    Effect m t rd wr p free := by
  unfold Effect
  dsimp only
  rw [accepted fit]
  simp only [action_length valid]
  refine ⟨counter,?_,fields.bytes valid,?_⟩
  · rw [size_eq];exact count
  · intro a ha allowed
    obtain ⟨k,l,g⟩ := allowed (by
      intro empty
      have len := congrArg List.length empty
      rw [action_length valid,List.length_nil] at len
      have := (size_bounds valid).1
      omega)
    rw [size_eq] at g
    exact kept a ha k l g

#print axioms committed
end Quic.SendVN
