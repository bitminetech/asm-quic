import Proofs.QuicOnClientHelloDeferred

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (wordAt written wordWritten)

def remember (q : Offers) (payload : Wire) : Offers := {q with params := some payload}

variable {q : Offers} {payload xs : Wire} {cur : Address} {b : Buffers} {m t : Bytes}

theorem rememberDeferred (h : Span b m cur (payload ++ xs)) :
    Deferred b m (remember q payload) cur := by
  intro data eq
  change some payload = some data at eq
  cases eq
  exact ⟨xs,h⟩

theorem rememberParams (prior : q.params = none) :
    indicators (remember q payload) = indicators q ||| 16 := by
  have rotate (x y z : Address) : x ||| (y ||| z) = y ||| (x ||| z) := by
    rw [← BitVec.or_assoc,BitVec.or_comm x y,BitVec.or_assoc]
  simp [remember,indicators,prior,BitVec.or_assoc,BitVec.or_comm,rotate]

private theorem selectBit (choice : Bool) (bit mask : Address) :
    (if choice then bit else 0) &&& mask = if choice then bit &&& mask else 0 := by
  cases choice <;> simp

theorem mask_tls13 (q : Offers) :
    indicators q &&& 1 = if q.tls13 then 1 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_tls13 (q : Offers) : (indicators q).getLsbD 0 = q.tls13 := by
  have eq := congrArg (fun v : Address => v.getLsbD 0) (mask_tls13 q)
  cases h : q.tls13 <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_cipher (q : Offers) :
    indicators q &&& 2 = if q.cipher then 2 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_cipher (q : Offers) : (indicators q).getLsbD 1 = q.cipher := by
  have eq := congrArg (fun v : Address => v.getLsbD 1) (mask_cipher q)
  cases h : q.cipher <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_signature (q : Offers) :
    indicators q &&& 4 = if q.signature then 4 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_signature (q : Offers) : (indicators q).getLsbD 2 = q.signature := by
  have eq := congrArg (fun v : Address => v.getLsbD 2) (mask_signature q)
  cases h : q.signature <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_alpn (q : Offers) :
    indicators q &&& 8 = if q.alpn then 8 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_alpn (q : Offers) : (indicators q).getLsbD 3 = q.alpn := by
  have eq := congrArg (fun v : Address => v.getLsbD 3) (mask_alpn q)
  cases h : q.alpn <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_params (q : Offers) :
    indicators q &&& 16 = if q.params.isSome then 16 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_params (q : Offers) : (indicators q).getLsbD 4 = q.params.isSome := by
  have eq := congrArg (fun v : Address => v.getLsbD 4) (mask_params q)
  cases h : q.params.isSome <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_x25519 (q : Offers) :
    indicators q &&& 32 = if q.x25519 then 32 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_x25519 (q : Offers) : (indicators q).getLsbD 5 = q.x25519 := by
  have eq := congrArg (fun v : Address => v.getLsbD 5) (mask_x25519 q)
  cases h : q.x25519 <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_p256 (q : Offers) :
    indicators q &&& 64 = if q.p256 then 64 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_p256 (q : Offers) : (indicators q).getLsbD 6 = q.p256 := by
  have eq := congrArg (fun v : Address => v.getLsbD 6) (mask_p256 q)
  cases h : q.p256 <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem mask_share (q : Offers) :
    indicators q &&& 128 = if q.share.isSome then 128 else 0 := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem bit_share (q : Offers) : (indicators q).getLsbD 7 = q.share.isSome := by
  have eq := congrArg (fun v : Address => v.getLsbD 7) (mask_share q)
  cases h : q.share.isSome <;> simp [h,BitVec.getLsbD_and] at eq ⊢ <;> exact eq

theorem maskByte (q : Offers) : indicators q &&& 255 = indicators q := by
  simp only [indicators,BitVec.and_or_distrib_right,selectBit]
  simp

theorem lowFlags (q : Offers) : ((indicators q).setWidth 8).setWidth 64 = indicators q := by
  have eq := maskByte q
  apply BitVec.setWidth_setWidth_eq_self
  rw [← eq,BitVec.lt_def,BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end Quic.OnClientHello.Registered
