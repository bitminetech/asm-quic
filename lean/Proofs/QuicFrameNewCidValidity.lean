import Proofs.QuicFrameNewCidSize
import Expected.QuicFrameNewCidPublic

namespace Quic.FrameNewCid.Registered

open EthLib.Networking.Quic (Varint)

def complete (stop : Nat) : Option Prefix → Bool
  | none => false
  | some h => decide (Fits h.seq h.prior h.cursor h.size stop)

theorem failed (stop : Nat) (w : List UInt8) (bad : parse stop w = none) :
    complete stop (prefixData stop w) = false := by
  rw [parse_decode] at bad
  unfold prefixData
  unfold decode at bad
  cases h : Varint.decodeList w with
  | error _ => rfl
  | ok pair =>
    obtain ⟨seq,tail⟩ := pair
    simp only
    cases r : Varint.decodeList tail with
    | error _ => rfl
    | ok pair =>
      obtain ⟨prior,rest⟩ := pair
      simp only [h,r] at bad
      cases rest with
      | nil => simp [complete,Fits]
      | cons n xs =>
        simp only [finish] at bad
        simp only [complete,List.headD_cons,List.length_cons,decide_eq_false_iff_not,Fits]
        intro ok
        rw [if_pos (by omega)] at bad
        contradiction

end Quic.FrameNewCid.Registered
