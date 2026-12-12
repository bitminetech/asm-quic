import Expected.QuicAlpnLibp2pReference

namespace Quic.AlpnLibp2p

open EthLib.Networking.Quic.Tls Wire
open EthLib.Networking.Encoding

private theorem readUint16 (hi lo : UInt8) (rest : List UInt8) :
    Wire.uint 2 (hi :: lo :: rest) = .ok (uint16 hi lo, rest) := by
  change Except.ok (EthLib.Base.ByteOrder.ofBE [hi, lo], rest) = _
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl,
    uint16, Nat.mul_comm]

private theorem readUint8 (byte : UInt8) (rest : List UInt8) :
    Wire.uint 1 (byte :: rest) = .ok (byte.toNat, rest) := by
  change Except.ok (EthLib.Base.ByteOrder.ofBE [byte], rest) = _
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]

private theorem readName (size : UInt8) (rest : List UInt8) :
    (readAlpnName (size :: rest)).toOption =
      if 1 ≤ size.toNat ∧ size.toNat ≤ rest.length then
        some ((rest.take size.toNat).toByteArray, rest.drop size.toNat)
      else none := by
  have hmax := size.toBitVec.isLt
  change size.toNat < 256 at hmax
  have hb : size.toNat ≤ 255 := by omega
  by_cases hmin : 1 ≤ size.toNat
  · by_cases hfits : size.toNat ≤ rest.length
    · simp [readAlpnName, blob, readUint8, require, ByteReader.require,
        ByteReader.bytes, StateT.bind, StateT.pure, bind, pure, Except.bind,
        Except.pure, hmin, hb, hfits, Except.toOption]
    · have htruncated : min size.toNat rest.length ≠ size.toNat := by omega
      simp [readAlpnName, blob, readUint8, require, ByteReader.require,
        ByteReader.bytes, StateT.bind, bind, Except.bind,
        hmin, hb, hfits, htruncated, Except.toOption]
  · simp [readAlpnName, blob, readUint8, require, ByteReader.require,
      StateT.bind, bind, Except.bind, hmin, Except.toOption]

private theorem decodeMany (fuel : Nat) (bytes : List UInt8) :
    (Wire.many readAlpnName fuel bytes).toOption.map
        (fun names => names.any (fun name => name.data.toList == protocol)) =
      scan fuel bytes := by
  induction fuel generalizing bytes with
  | zero => cases bytes <;> rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons size rest =>
      have hn := readName size rest
      cases hname : readAlpnName (size :: rest) with
      | error err =>
        have hinvalid : ¬ (1 ≤ size.toNat ∧ size.toNat ≤ rest.length) := by
          intro h
          simp [hname, h, Except.toOption] at hn
        simp [scan, Wire.many, hname, hinvalid, bind, Except.bind, Except.toOption]
      | ok name =>
        have hvalid : 1 ≤ size.toNat ∧ size.toNat ≤ rest.length := by
          by_cases h : 1 ≤ size.toNat ∧ size.toNat ≤ rest.length
          · exact h
          · simp [hname, h, Except.toOption] at hn
        have hpair : name = ((rest.take size.toNat).toByteArray, rest.drop size.toNat) := by
          simpa [hname, hvalid, Except.toOption] using hn
        subst name
        have hrest := ih (rest.drop size.toNat)
        cases hmany : Wire.many readAlpnName fuel (rest.drop size.toNat) with
        | error err =>
          simp [hmany, Except.toOption] at hrest
          simp [scan, Wire.many, hname, hvalid, hmany, ← hrest, bind, Except.bind,
            Except.toOption]
        | ok names =>
          simp [hmany, Except.toOption] at hrest
          simp [scan, Wire.many, hname, hvalid, hmany, ← hrest, bind, Except.bind,
            pure, Except.pure, Except.toOption]

theorem reference_correct : ReferenceExpected := by
  intro bytes
  simp only [offersLibp2p, decodePayload, PayloadForm.type, EthLib.Base.ensure, if_pos True.intro,
    bind, Except.bind, List.size_toByteArray, List.data_toByteArray, List.toList_toArray]
  by_cases he : bytes.length ≤ 65535
  · simp [he]
    cases bytes with
    | nil => rfl
    | cons hi tail =>
      cases tail with
      | nil => rfl
      | cons lo rest =>
        simp [exact, readPayload, items, blob, readUint16, require, ByteReader.require,
          ByteReader.bytes, StateT.bind, StateT.pure, StateT.lift, bind, pure, Except.bind,
          Except.pure, Except.mapError]
        have hmax : rest.length ≤ 65533 := by simp at he; omega
        by_cases hbounds : 2 ≤ uint16 hi lo ∧ uint16 hi lo ≤ 65535
        · simp only [hbounds]
          by_cases hdeclared : uint16 hi lo = rest.length
          · simp only [hdeclared]
            have hd := decodeMany rest.length rest
            rw [← entries] at hd
            have hmin : 2 ≤ rest.length := hdeclared ▸ hbounds.1
            cases hp : entries readAlpnName rest with
            | error err =>
              simp [hp, Except.toOption] at hd
              simp [hp, wireOffers, hmin, hmax, hdeclared, ← hd]
            | ok names =>
              simp [hp, Except.toOption] at hd
              simp [hp, wireOffers, hmin, hmax, hdeclared, ← hd]
          · by_cases hfits : uint16 hi lo ≤ rest.length
            · have hleft : rest.drop (uint16 hi lo) ≠ [] := by
                intro hd
                have hlen := congrArg List.length hd
                simp at hlen
                omega
              cases hp : entries readAlpnName (rest.take (uint16 hi lo)) <;>
                simp [hfits, hp, hleft, wireOffers, hdeclared, throw, throwThe]
            · have htruncated : min (uint16 hi lo) rest.length ≠ uint16 hi lo := by omega
              simp [htruncated, wireOffers, hdeclared]
        · have hn : ¬ (2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
            intro ⟨hmin, hdeclared⟩
            omega
          by_cases hm : 2 ≤ rest.length
          · simp [hbounds, wireOffers, show uint16 hi lo ≠ rest.length from fun h => hn ⟨hm, h⟩]
          · simp [hbounds, wireOffers, hm]
  · cases bytes with
    | nil => simp at he
    | cons hi tail =>
      cases tail with
      | nil => simp at he
      | cons lo rest =>
        have ho : ¬ rest.length ≤ 65533 := by simp at he; omega
        simp [wireOffers, ho]

end Quic.AlpnLibp2p
