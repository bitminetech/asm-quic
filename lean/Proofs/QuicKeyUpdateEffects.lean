import Proofs.QuicKeyUpdateFrame

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

def Allowed (i k : Nat) :=
  (1608 ≤ i ∧ i+k ≤ 1704) ∨ (1832 ≤ i ∧ i+k ≤ 2008) ∨ (2016 ≤ i ∧ i+k ≤ 2024)

instance (i k : Nat) : Decidable (Allowed i k) := by unfold Allowed; infer_instance

def Framed (lo : Addr) (n : Nat) (p : Args) (m t : Reader) :=
  ∀ a, ¬within lo n a → ¬writable p a → t a = m a

theorem Buffers.allow (g : Buffers lo n p) (d : Allowed i k) (pos : 0 < k)
    (h : within (field p i) k a) : writable p a := by
  have x : (p.conn+1608).toNat = p.conn.toNat + 1608 := g.loc (i:=1608) (by decide)
  have y : (p.conn+1832).toNat = p.conn.toNat + 1832 := g.loc (i:=1832) (by decide)
  have z : (p.conn+2016).toNat = p.conn.toNat + 2016 := g.loc (i:=2016) (by decide)
  unfold Allowed at d
  have := g.loc (i:=i) (by omega)
  unfold writable
  unfold within at *
  omega

theorem Change.framed (h : Change lo n p i k m t) (g : Buffers lo n p)
    (d : Allowed i k) (pos : 0 < k) : Framed lo n p m t :=
  fun a f w => h a f (fun z => w (g.allow d pos z))

theorem Framed.trans (h : Framed lo n p m t) (q : Framed lo n p t u) :
    Framed lo n p m u := fun a f w => (q a f w).trans (h a f w)

theorem Framed.constants (h : Framed lo n p m t) (g : Buffers lo n p) (c : Constants p m) :
    Constants p t := by
  constructor
  · rw [← c.update]
    apply collect_eq
    intro z hz
    exact h _ (g.update.away hz) (fun x => (g.separate _ x).1 (inside g.update.bound hz))
  · rw [← c.labels]
    apply collect_eq
    intro z hz
    exact h _ (g.labels.away hz) (fun x => (g.separate _ x).2 (inside g.labels.bound hz))

theorem Framed.roleEq (h : Framed lo n p m t) (g : Buffers lo n p) : role p t = role p m := by
  apply Quic.InstallKeys.wordSame
  intro z hz
  have r : Span lo n (p.conn+16) 8 := g.span (i:=16) (by decide) (by decide)
  have x : (p.conn+1608).toNat = p.conn.toNat + 1608 := g.loc (i:=1608) (by decide)
  have y : (p.conn+1832).toNat = p.conn.toNat + 1832 := g.loc (i:=1832) (by decide)
  have w : (p.conn+2016).toNat = p.conn.toNat + 2016 := g.loc (i:=2016) (by decide)
  have e : (p.conn+16).toNat = p.conn.toNat + 16 := g.loc (i:=16) (by decide)
  have := inside r.bound hz
  apply h _ (r.away hz)
  unfold writable
  unfold within at *
  omega

theorem Outside.readEq (h : Outside lo n m t) (s : Span lo n a k) :
    collect t a k = collect m a k :=
  collect_eq fun _ hi => h _ (s.away hi)

theorem Outside.framed (h : Outside lo n m t) (p : Args) : Framed lo n p m t :=
  fun a f _ => h a f

theorem Change.phaseEq (h : Change lo n p i k m t) (g : Buffers lo n p)
    (w : i+k ≤ 1992) : phase p t = phase p m :=
  h.wordEq g (j:=1992) (by omega) (by decide) (.inr w)

theorem valid (p : Args) (m : Reader) (r : role p m = 0 ∨ role p m = 1)
    (b : phase p m = 0 ∨ phase p m = 1) : Valid (input p m) :=
  ⟨r,b,collect_size _ _ _,collect_size _ _ _,collect_size _ _ _,collect_size _ _ _,collect_size _ _ _⟩

end Quic.KeyUpdate
