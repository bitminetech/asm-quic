import Expected.QuicHandshakeKeysMemory
import Proofs.QuicHandshakeKeysReference
import Proofs.QuicNextRxKeysMemory
import Proofs.QuicInstallKeysMemory
import Proofs.QuicMessageHashMemory

namespace Quic.HandshakeKeys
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
  slice (i:=d.slot) g.tls (by cases d <;> decide) (by cases d <;> decide) (Nat.le_refl n)

theorem digest (g : Buffers lo n p) : Span lo n (p.tls+616) 32 :=
  slice (i:=616) g.tls (by decide) (by decide) (Nat.le_refl n)

theorem digestIn (g : Buffers lo n p) : Covers p.tls 8168 (p.tls+616) 32 :=
  component (i:=616) g.tls (by decide) (by decide)

theorem slotIn (g : Buffers lo n p) (d : Side) : Covers p.tls 8168 (buffer p d) 32 :=
  component (i:=d.slot) g.tls (by cases d <;> decide) (by cases d <;> decide)

theorem flagAddr (p : Args) : Quic.InstallKeys.record (pair p) = p.conn+840 := rfl

theorem keyAddr (p : Args) : Quic.InstallKeys.output (pair p) = p.conn+1112 := by
  rw [Quic.InstallKeys.output,flagAddr,atByte,BitVec.add_assoc];rfl

theorem flagSpan (g : Buffers lo n p) : Span lo n (p.conn+840) 8 :=
  slice (i:=840) g.conn (by decide) (by decide) (Nat.le_refl n)

theorem keySpan (g : Buffers lo n p) : Span lo n (p.conn+1112) 96 :=
  slice (i:=1112) g.conn (by decide) (by decide) (Nat.le_refl n)

structure Locations (p : Args) : Prop where
  role : (p.conn+16).toNat = p.conn.toNat+16
  flag : (p.conn+840).toNat = p.conn.toNat+840
  key : (p.conn+1112).toNat = p.conn.toNat+1112
  client : (buffer p .client).toNat = p.tls.toNat+120
  server : (buffer p .server).toNat = p.tls.toNat+152
  secret : (p.tls+88).toNat = p.tls.toNat+88
  master : (p.tls+184).toNat = p.tls.toNat+184
  hash : (p.tls+616).toNat = p.tls.toNat+616
  bytes : (p.tls+728).toNat = p.tls.toNat+728

theorem locations (g : Buffers lo n p) : Locations p :=
  ⟨pos g.conn.bound (i:=16) (by decide),
   pos g.conn.bound (i:=840) (by decide),
   pos g.conn.bound (i:=1112) (by decide),
   pos g.tls.bound (i:=120) (by decide),
   pos g.tls.bound (i:=152) (by decide),
   pos g.tls.bound (i:=88) (by decide),
   pos g.tls.bound (i:=184) (by decide),
   pos g.tls.bound (i:=616) (by decide),
   pos g.tls.bound (i:=728) (by decide)⟩

theorem changed (g : Buffers lo n p) (w : Quic.InstallKeys.writable (pair p) a) :
    within p.conn 1336 a ∧ ¬within (p.conn+16) 8 a := by
  obtain ⟨r,f,k,_⟩ := locations g
  unfold Quic.InstallKeys.writable at w
  rw [flagAddr,keyAddr] at w
  unfold within at *
  omega

theorem secretSpan (g : Buffers lo n p) : Span lo n (p.tls+88) 32 :=
  slice (i:=88) g.tls (by decide) (by decide) (Nat.le_refl n)

theorem masterSpan (g : Buffers lo n p) : Span lo n (p.tls+184) 32 :=
  slice (i:=184) g.tls (by decide) (by decide) (Nat.le_refl n)

theorem touchIn (g : Buffers lo n p) (w : touches p a) : within p.tls 8168 a := by
  rcases w with h|h
  · exact digestIn g _ h
  · exact component (i:=88) g.tls (by decide) (k:=96) (by decide) _ h

theorem slotLoc (g : Buffers lo n p) (d : Side) :
    (buffer p d).toNat = p.tls.toNat + d.slot :=
  pos g.tls.bound (i:=d.slot) (by cases d <;> decide)

theorem slotBounds (d : Side) : 120 ≤ d.slot ∧ d.slot ≤ 152 := by cases d <;> decide

theorem Buffers.secrets (g : Buffers lo n p) (c : Covers lo n b child) (d : Side) :
    Quic.DeriveSecret.Buffers b child (derive p d) := by
  have master : Span lo n (p.tls+88) 32 :=
    slice (i:=88) g.tls (by decide) (by decide) (Nat.le_refl n)
  have label : Span lo n (literal p d) 12 :=
    slice (i:=d.src) g.labels (by cases d <;> decide) (by cases d <;> decide) (Nat.le_refl n)
  refine ⟨⟨by change 12 ≤ 32;decide,by change 32 ≤ 32;decide,by change 32 ≤ 64;decide,
    Quic.NextRxKeys.narrow master c,Quic.NextRxKeys.narrow label c,Quic.NextRxKeys.narrow (digest g) c,
    Quic.NextRxKeys.narrow (slot g d) c⟩,?_⟩
  intro x w
  change within (p.tls+616) 32 x at w
  change ¬within (p.tls+88) 32 x ∧ ¬within (literal p d) 12 x ∧ ¬within (buffer p d) 32 x
  refine ⟨?_,?_,?_⟩
  · have := (locations g).hash
    have := (locations g).secret
    unfold within at *
    omega
  · have keep := (g.separate x (.inl (.inl (.inl w)))).1
    exact fun h => keep (component (i:=d.src) g.labels (by cases d <;> decide)
      (k:=12) (by cases d <;> decide) x h)

  · have := (locations g).hash
    have := slotLoc g d
    have := slotBounds d
    unfold within at *
    omega

theorem Buffers.installation (g : Buffers lo n p) (c : Covers lo n b child) :
    Quic.InstallKeys.Buffers b child (pair p) := by
  have space : Span lo n (p.conn+840) 496 :=
    slice (i:=840) g.conn (by decide) (by decide) (Nat.le_refl n)
  refine ⟨by change 1 < 3;decide,Quic.NextRxKeys.narrow (roles g) c,Quic.NextRxKeys.narrow space c,
    Quic.NextRxKeys.narrow (slot g .client) c,Quic.NextRxKeys.narrow (slot g .server) c,
    Quic.NextRxKeys.narrow g.pool c,?_⟩
  intro x w
  obtain ⟨a,r⟩ := changed g w
  exact ⟨fun f => g.distinct _ (slotIn g .client _ f) a,
    fun f => g.distinct _ (slotIn g .server _ f) a,(g.separate x (.inl (.inr w))).2,r⟩

theorem Buffers.expand (g : Buffers lo n p) (c : Covers lo n b child) :
    Quic.ExpandLabel.Buffers b child (expandArgs p) :=
  ⟨by change 7 ≤ 32;decide,by change 32 ≤ 32;decide,by change 32 ≤ 64;decide,
    Quic.NextRxKeys.narrow (secretSpan g) c,
    Quic.NextRxKeys.narrow (slice (i:=176) (k:=7) g.labels (by decide) (by decide) (Nat.le_refl n)) c,
    Quic.NextRxKeys.narrow (slice (i:=32) (k:=32) g.labels (by decide) (by decide) (Nat.le_refl n)) c,
    Quic.NextRxKeys.narrow (masterSpan g) c⟩

theorem source (s : Span lo n a 32) (c : Covers lo n b child) :
    Quic.HkdfExtract.Source b child a :=
  fun _ => ⟨s.bound,(Quic.NextRxKeys.narrow s c).apart⟩

theorem Buffers.start (g : Buffers lo n p) (c : Covers lo n b child) :
    Quic.HkdfExtract.Buffers b child (initial p) := by
  have u : Span lo n p.labels 32 :=
    ⟨by have := g.labels.bound;omega,fun x w => g.labels.apart _ (by unfold within at *;omega)⟩
  have v : Span lo n (p.tls+56) 32 := slice (i:=56) g.tls (by decide) (by decide) (Nat.le_refl n)
  refine ⟨source u c,source v c,(secretSpan g).bound,?_,
    fun a w k => (secretSpan g).apart _ k (c a w)⟩
  change (p.tls+88).toNat % 8 = 0
  rw [(locations g).secret]
  have := g.aligned
  omega

theorem Buffers.finish (g : Buffers lo n p) (c : Covers lo n b child) :
    Quic.HkdfExtract.Buffers b child (finalArgs p) := by
  refine ⟨source (masterSpan g) c,fun h => False.elim (h rfl),(masterSpan g).bound,?_,
    fun a w k => (masterSpan g).apart _ k (c a w)⟩
  change (p.tls+184).toNat % 8 = 0
  rw [(locations g).master]
  have := g.aligned
  omega

end Quic.HandshakeKeys
