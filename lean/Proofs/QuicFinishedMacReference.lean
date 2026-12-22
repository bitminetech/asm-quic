import Reference.QuicFinishedMac
import Proofs.QuicExpandLabelReference
import Proofs.QuicHkdfExtractReference

namespace Quic.FinishedMac
open Quic.HkdfExtract (block valid)
open Crypto.Reference

theorem expansion_valid {x : Input} (h : Valid x) : Quic.ExpandLabel.Admitted (expansion x) :=
  ⟨h.1,by change label.length ≤ 32;decide +kernel,by change 0 ≤ 32;decide,by change 32 ≤ 64;decide⟩

theorem keyLength (x : Input) : (key x).length = 32 :=
  Quic.ExpandLabel.resultLength (expansion x)

theorem digestLength (x : Input) : (digest x).length = 32 := by
  simp [digest,Quic.MessageHash.hashed]

theorem sizes (x : Input) : (reference x).digest.length = 32 ∧ (reference x).mac.length = 32 :=
  ⟨digestLength x,by simp [reference]⟩

theorem call (x : Input) :
    let k := block (some (key x))
    let d := block (some (digest x))
    k.WellFormed ∧ d.WellFormed ∧ hmacScratchRequired d ≤ 160 ∧
    hmacSha256 k d 160 = .ok (Quic.HkdfExtract.mac (some (key x)) (some (digest x)))
      (hmacInner d (hmacKey k) 160) := by
  have hk : valid (some (key x)) := keyLength x
  have hd : valid (some (digest x)) := digestLength x
  have room := Quic.HkdfExtract.room hd
  refine ⟨Quic.HkdfExtract.layout hk,Quic.HkdfExtract.layout hd,room,?_⟩
  exact if_neg (Nat.not_lt.mpr room)

theorem macBytes (x : Input) : (reference x).mac =
    Quic.HkdfExtract.reference (some (key x)) (some (digest x)) := by
  rw [Quic.HkdfExtract.result]
  rfl

end Quic.FinishedMac
#print axioms Quic.FinishedMac.call
#print axioms Quic.FinishedMac.macBytes
