import Expected.QuicAppKeysMemory
import Proofs.QuicAppKeysReference
import Proofs.QuicNextRxKeysMemory
import Proofs.QuicInstallKeysMemory
import Proofs.QuicMessageHashMemory

namespace Quic.AppKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference


def Covers (lo : Addr) (n : Nat) (b : Addr) (child : Nat) :=
  ∀ a, within b child a → within lo n a

theorem component (s : Span lo n a j) (fit : i < j) (endAt : i+k ≤ j) :
    Covers a j (atByte a i) k := by
  have := pos s.bound fit
  unfold Covers within
  intros
  omega

theorem roles (g : Buffers lo n p) : Span lo n (p.conn+16) 8 :=
  slice (i:=16) g.conn (by decide) (by decide) (Nat.le_refl n)

theorem slot (g : Buffers lo n p) (d : Side) : Span lo n (buffer p d) 32 :=
  slice (i:=d.slot) g.conn (by cases d <;> decide) (by cases d <;> decide) (Nat.le_refl n)

theorem digest (g : Buffers lo n p) : Span lo n (p.tls+616) 32 :=
  slice (i:=616) g.tls (by decide) (by decide) (Nat.le_refl n)

theorem digestIn (g : Buffers lo n p) : Covers p.tls 8168 (p.tls+616) 32 :=
  component (i:=616) g.tls (by decide) (by decide)

theorem slotIn (g : Buffers lo n p) (d : Side) : Covers p.conn 1944 (buffer p d) 32 :=
  component (i:=d.slot) g.conn (by cases d <;> decide) (by cases d <;> decide)

theorem flagAddr (p : Args) : Quic.InstallKeys.record (pair p) = p.conn+1336 := rfl

theorem keyAddr (p : Args) : Quic.InstallKeys.output (pair p) = p.conn+1608 := by
  rw [Quic.InstallKeys.output,flagAddr,atByte,BitVec.add_assoc];rfl

theorem flagSpan (g : Buffers lo n p) : Span lo n (p.conn+1336) 8 :=
  slice (i:=1336) g.conn (by decide) (by decide) (Nat.le_refl n)

theorem keySpan (g : Buffers lo n p) : Span lo n (p.conn+1608) 96 :=
  slice (i:=1608) g.conn (by decide) (by decide) (Nat.le_refl n)

structure Locations (p : Args) : Prop where
  role : (p.conn+16).toNat = p.conn.toNat+16
  flag : (p.conn+1336).toNat = p.conn.toNat+1336
  key : (p.conn+1608).toNat = p.conn.toNat+1608
  client : (buffer p .client).toNat = p.conn.toNat+1832
  server : (buffer p .server).toNat = p.conn.toNat+1864
  next : (p.conn+1896).toNat = p.conn.toNat+1896
  master : (p.tls+184).toNat = p.tls.toNat+184
  hash : (p.tls+616).toNat = p.tls.toNat+616
  bytes : (p.tls+728).toNat = p.tls.toNat+728

theorem locations (g : Buffers lo n p) : Locations p :=
  ⟨pos g.conn.bound (i:=16) (by decide),
   pos g.conn.bound (i:=1336) (by decide),
   pos g.conn.bound (i:=1608) (by decide),
   pos g.conn.bound (i:=1832) (by decide),
   pos g.conn.bound (i:=1864) (by decide),
   pos g.conn.bound (i:=1896) (by decide),
   pos g.tls.bound (i:=184) (by decide),
   pos g.tls.bound (i:=616) (by decide),
   pos g.tls.bound (i:=728) (by decide)⟩

theorem changed (g : Buffers lo n p) (w : Quic.InstallKeys.writable (pair p) a) :
    within p.conn 1944 a ∧ ¬within (p.conn+16) 8 a ∧ ¬within (buffer p .client) 32 a ∧
    ¬within (buffer p .server) 32 a ∧ ¬within (p.conn+1896) 48 a := by
  obtain ⟨r,f,k,c,s,x,_,_,_⟩ := locations g
  unfold Quic.InstallKeys.writable at w
  rw [flagAddr,keyAddr] at w
  unfold within at *
  omega

theorem Buffers.secrets (g : Buffers lo n p) (c : Covers lo n b child) (d : Side) :
    Quic.DeriveSecret.Buffers b child (derive p d) := by
  have master : Span lo n (p.tls+184) 32 :=
    slice (i:=184) g.tls (by decide) (by decide) (Nat.le_refl n)
  have label : Span lo n (literal p d) 12 :=
    slice (i:=d.src) g.labels (by cases d <;> decide) (by cases d <;> decide) (Nat.le_refl n)
  refine ⟨⟨by change 12 ≤ 32;decide,by change 32 ≤ 32;decide,by change 32 ≤ 64;decide,
    Quic.NextRxKeys.narrow master c,Quic.NextRxKeys.narrow label c,Quic.NextRxKeys.narrow (digest g) c,
    Quic.NextRxKeys.narrow (slot g d) c⟩,?_⟩
  intro x w
  change within (p.tls+616) 32 x at w
  change ¬within (p.tls+184) 32 x ∧ ¬within (literal p d) 12 x ∧ ¬within (buffer p d) 32 x
  refine ⟨?_,?_,fun h => g.distinct x (digestIn g x w) (slotIn g d x h)⟩
  · have := (locations g).hash
    have := (locations g).master
    unfold within at *
    omega
  · have keep := (g.separate x (.inl (.inl (.inl w)))).1
    exact fun h => keep (component (i:=d.src) g.labels (by cases d <;> decide)
      (k:=12) (by cases d <;> decide) x h)

theorem Buffers.installation (g : Buffers lo n p) (c : Covers lo n b child) :
    Quic.InstallKeys.Buffers b child (pair p) := by
  have space : Span lo n (p.conn+1336) 496 :=
    slice (i:=1336) g.conn (by decide) (by decide) (Nat.le_refl n)
  refine ⟨by change 2 < 3;decide,Quic.NextRxKeys.narrow (roles g) c,Quic.NextRxKeys.narrow space c,
    Quic.NextRxKeys.narrow (slot g .client) c,Quic.NextRxKeys.narrow (slot g .server) c,
    Quic.NextRxKeys.narrow g.pool c,?_⟩
  intro x w
  obtain ⟨_,r,l,h,_⟩ := changed g w
  exact ⟨l,h,(g.separate x (.inl (.inr w))).2.1,r⟩

theorem Buffers.next (g : Buffers lo n p) (c : Covers lo n b child)
    (scratch : Covers b child p.tmp 32) : Quic.NextRxKeys.Buffers b child (updateArgs p) :=
  ⟨Quic.NextRxKeys.narrow g.conn c,Quic.NextRxKeys.narrow g.ku c,
    Quic.NextRxKeys.narrow g.pool c,scratch,fun a w => (g.separate a (.inr w)).2⟩

end Quic.AppKeys
