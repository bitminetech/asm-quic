import Proofs.QuicHandshakeKeysFinish
namespace Quic.HandshakeKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] traffic Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference


def Stable (lo : Addr) (n : Nat) (t u : Reader) := ∀ a, ¬within lo n a → u a = t a

theorem Stable.collect (h : Stable lo n t u) (g : Span lo n a i) :
    Quic.ExpandLabel.collect u a i = Quic.ExpandLabel.collect t a i := by
  apply collect_eq
  exact fun _ hi => h _ (g.away hi)

theorem Secrets.move {both : Bool} (h : Secrets lo n p len m t both) (g : Buffers lo n p)
    (k : Stable lo n t u) : Secrets lo n p len m u both :=
  ⟨(k.collect (secretSpan g)).trans h.secret,digestKeep g h.digest (fun a w => k a ((HandshakeKeys.digest g).apart a w)),
    (k.collect (slot g .client)).trans h.client,
    fun yes => (k.collect (slot g .server)).trans (h.server yes),
    fun a f w => (k a f).trans (h.frame a f w)⟩

theorem Active.move (h : Active lo n p len m t) (g : Buffers lo n p)
    (k : Stable lo n t u) : Active lo n p len m u := by
  refine ⟨(k.collect (secretSpan g)).trans h.secret,digestKeep g h.digest (fun a w => k a ((HandshakeKeys.digest g).apart a w)),
    (k.collect (slot g .client)).trans h.client,(k.collect (slot g .server)).trans h.server,
    ?_,(k.collect (keySpan g)).trans h.keys,fun a f w => (k a f).trans (h.frame a f w)⟩
  rw [← h.flags]
  apply Quic.InstallKeys.wordSame
  exact fun _ hi => k _ ((flagSpan g).away hi)

theorem Started.move (h : Started lo n p len m t) (g : Buffers lo n p) (k : Stable lo n t u) :
    Started lo n p len m u :=
  ⟨(k.collect (secretSpan g)).trans h.secret,fun a f w => (k a f).trans (h.frame a f w)⟩

theorem Expanded.move (h : Expanded lo n p len m t) (g : Buffers lo n p) (k : Stable lo n t u) :
    Expanded lo n p len m u :=
  ⟨h.toPreserved.step g (b:=lo) (child:=n) (fun _ q => q) (fun a f _ => k a f),
    (k.collect (masterSpan g)).trans h.salt⟩

end Quic.HandshakeKeys
