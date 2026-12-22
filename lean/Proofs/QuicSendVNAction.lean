import Expected.QuicSendVNKey
import Proofs.QuicSendVNSize
import Proofs.QuicActionGeometry

namespace Quic.SendVN
open Quic.Baseline Quic.Put24.Contract

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem actionGeometry {os : Profile} {image : List UInt8} {rd : Words} {p : Pointers}
    {l : Layout} {sf valid : Address → Prop} {entry req out sp ret : Address}
    (g : Geometry rd p l sf valid)
    (code : entry.toNat + image.length ≤ 2^64)
    (codeFree : ∀ i < image.length, Clear p l sf (offset entry i))
    (aligned : req.toNat % 8 = 0)
    (first : sp.toNat + os.stack ≤ req.toNat)
    (second : req.toNat + 16 = out.toNat)
    (room : out.toNat + 8 ≤ 2^64)
    (used : ∀ a : Address, sp.toNat ≤ a.toNat → a.toNat < out.toNat+8 → ¬sf a)
    (dist : Nat) (small : dist < 2^64) (far : image.length ≤ dist)
    (pc : ret = offset entry dist) :
    Quic.Action.Registered.Geometry os image (actionKey l entry req out sp ret) := by
  have sep (a : Address) (ha : (Region.mk entry image.length).Contains a) :
      Clear p l sf a := by
    change entry.toNat ≤ a.toNat ∧ a.toNat < entry.toNat + image.length at ha
    have eq : a = offset entry (a.toNat-entry.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [offset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    exact eq.symm ▸ codeFree _ (by omega : a.toNat-entry.toNat < image.length)
  obtain ⟨lo,_,al⟩ := actionBounds g.dBound g.sBound
  refine ⟨⟨g.used,g.countAlign,Nat.le_trans (by decide : 16 ≤ 80) lo,al⟩,
    g.queue.bound,?_,?_,?_,code,g.queueAlign,aligned,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Quic.Action.Registered.Public.input,Quic.Action.Registered.Public.list,
    Quic.Action.Registered.Public.result,Quic.Action.Registered.Public.stackRegion,
    Quic.Action.Registered.Public.code,actionKey,Region.Valid,Region.Disjoint,Region.Contains]
  · omega
  · omega
  · omega
  · omega
  · exact fun a h k => used _ (by omega) (by omega) (g.queue.allowedAt a h).1
  · exact fun a h k => used _ (by omega) (by omega) (g.queue.allowedAt a h).1
  · exact fun a h k => used _ (by omega) (by omega) (g.queue.allowedAt a h).1
  · intro a h k
    have x := (sep a k).2.2
    unfold Outside at x
    omega
  · intro a h k;omega
  · intro a h k;omega
  · exact fun a h k => used _ (by omega) (by omega) (sep a k).1
  · intro h
    have eq : (ret-entry).toNat = dist := by
      rw [pc,offset,BitVec.add_comm entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    rw [BitVec.toNat_sub_of_le h.1] at eq
    omega

end Quic.SendVN
