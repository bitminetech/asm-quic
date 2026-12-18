import Expected.QuicCertSpkiReference

namespace Quic.CertSpki
open EthLib.Networking.Libp2p.Tls

theorem splitPrefix {α : Type} {xs ys : List α} (m n : Nat)
    (_size : ys.length = m + n) :
    xs.take (m+n) = ys ↔ xs.take m = ys.take m ∧ (xs.drop m).take n = ys.drop m := by
  have h : xs.take (m+n) = xs.take m ++ (xs.drop m).take n := by
    have eq := List.take_append_drop m (xs.take (m+n))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left] at eq
    exact eq.symm
  constructor
  · rintro rfl
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    rw [h,a,b,List.take_append_drop]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reference_correct : ReferenceExpected := by
  intro bytes
  have p : p256Content.take 21 =
      [0x30,19] ++ CertAlg.oidContent ecPublicKeyOid ++ CertAlg.oidContent p256Oid := by decide
  have e : edContent.take 7 = [0x30,5] ++ CertAlg.oidContent CertAlg.ed25519Oid := by decide
  have pa : algorithm (p256Content.take 21) = 1 := by decide +kernel
  have ea : algorithm (edContent.take 7) = 2 := by decide +kernel
  have tailP : p256Content.drop 21 = [3,66,0,4] := by decide
  have tailE : edContent.drop 7 = [3,33,0] := by decide
  unfold reference requiredKind
  have sp := splitPrefix (xs := bytes) (ys := p256Content) 21 4 (by decide)
  have se := splitPrefix (xs := bytes) (ys := edContent) 7 3 (by decide)
  change (bytes.take 25 = p256Content ↔ _) at sp
  change (bytes.take 10 = edContent ↔ _) at se
  simp only [sp,se,tailP,tailE,← p,← e]
  by_cases a : bytes.take 21 = p256Content.take 21 <;>
    by_cases b : bytes.take 7 = edContent.take 7 <;> simp [a,b,pa,ea]

end Quic.CertSpki
