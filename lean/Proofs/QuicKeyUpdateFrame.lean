import Expected.QuicKeyUpdateMemory
import Proofs.QuicNextRxKeysMemory
import Proofs.QuicKeyUpdateReference
import Proofs.QuicInstallKeysMemory

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

theorem Buffers.loc (g : Buffers lo n p) (hi : i < 2024) :
    (field p i).toNat = p.conn.toNat + i := pos g.connection.bound hi

theorem Buffers.span (g : Buffers lo n p) (hi : i+k ≤ 2024) (hk : 0 < k) :
    Span lo n (field p i) k :=
  slice g.connection (by omega) hi (Nat.le_refl n)

theorem Change.stable (h : Change lo n p i k m t) (g : Buffers lo n p)
    (w : i < 2024) (f : j+l ≤ 2024) (d : j+l ≤ i ∨ i+k ≤ j)
    (z : Nat) (hz : z < l) : t (atByte (field p j) z) = m (atByte (field p j) z) := by
  have r := g.span f (by omega)
  have := g.loc w
  have := g.loc (i:=j) (by omega)
  have := inside r.bound hz
  apply h _ (r.away hz)
  unfold within at *
  omega

theorem Change.readEq (h : Change lo n p i k m t) (g : Buffers lo n p)
    (w : i < 2024) (f : j+l ≤ 2024) (d : j+l ≤ i ∨ i+k ≤ j) :
    read p j l t = read p j l m := collect_eq (h.stable g w f d)

theorem Change.wordEq (h : Change lo n p i k m t) (g : Buffers lo n p)
    (w : i < 2024) (f : j+8 ≤ 2024) (d : j+8 ≤ i ∨ i+k ≤ j) :
    read64 t (field p j) = read64 m (field p j) :=
  Quic.InstallKeys.wordSame (h.stable g w f d)

theorem Outside.trans (h : Outside lo n m t) (q : Outside lo n t u) :
    Outside lo n m u := fun a f => (q a f).trans (h a f)

theorem Change.before (h : Change lo n p i k t u) (q : Outside lo n m t) :
    Change lo n p i k m u := fun a f d => (h a f d).trans (q a f)

theorem Change.after (h : Change lo n p i k m t) (q : Outside lo n t u) :
    Change lo n p i k m u := fun a f d => (q a f).trans (h a f d)

end Quic.KeyUpdate
