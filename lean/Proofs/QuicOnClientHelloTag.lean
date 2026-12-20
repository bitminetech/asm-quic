import Proofs.QuicOnClientHelloDeferred

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.TPRead (Wire)
open Quic.OnEE (extension extension_span word_read)

theorem tagBound {wire value xs : Wire} {tag : Nat}
    (h : extension wire = some (tag,value,xs)) : tag < 65536 := by
  obtain ⟨a,b,c,d,_,key,_⟩ := extension_span h
  have read : OnEE.word [a,b] = some (tag,[]) := by simp [OnEE.word,key]
  obtain ⟨_,_,_,_,bound⟩ := word_read read
  exact bound

theorem smallEq {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^64 by omega),Nat.mod_eq_of_lt (show b < 2^64 by omega)]

end Quic.OnClientHello.Registered
