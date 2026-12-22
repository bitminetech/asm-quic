import Proofs.QuicKeyUpdateTransmit

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

structure Counters (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  toggled : phase p t = phase p m ^^^ 1
  firstPN : read64 t (p.conn+2000) = -1
  sent : read64 t (p.conn+2016) = 0
  frame : ∀ a, ¬within lo n a → ¬within (p.conn+1992) 16 a → ¬within (p.conn+2016) 8 a → t a = m a

theorem Counters.readEq (h : Counters lo n p m t) (g : Buffers lo n p)
    (bound : i+k ≤ 1992) : read p i k t = read p i k m := by
  apply collect_eq
  intro j hj
  have s := g.span (i:=i) (k:=k) (by omega) (by omega)
  have x : (p.conn+1992).toNat = p.conn.toNat + 1992 := g.loc (i:=1992) (by decide)
  have y : (p.conn+2016).toNat = p.conn.toNat + 2016 := g.loc (i:=2016) (by decide)
  have := g.loc (i:=i) (by omega)
  have := inside s.bound hj
  apply h.frame _ (s.away hj) <;> unfold within at * <;> omega

theorem Counters.framed (h : Counters lo n p m t) (g : Buffers lo n p) : Framed lo n p m t := by
  intro a f w
  exact h.frame a f (fun x => w (g.allow (i:=1992) (k:=16) (by decide) (by decide) x))
    (fun x => w (.inr (.inr x)))

theorem Active.finish (h : Active lo n p m t) (g : Buffers lo n p) (c : Covers lo n b child)
    (run : Quic.NextRxKeys.Post b child (nextArgs p) t u)
    (set : Counters lo n p u v) : Post lo n p m v := by
  have f : Change lo n p 1896 48 t u :=
    fun a far off => run.frame a (fun x => far (c a x)) off
  have next := run.keys
  rw [h.upcoming g] at next
  refine ⟨?_,?_,?_,?_,?_,?_,?_,set.firstPN,set.sent,
    (h.frame.trans (f.framed g (by decide) (by decide))).trans (set.framed g)⟩
  · exact (set.readEq g (i:=1832) (k:=32) (by decide)).trans
      ((f.readEq g (j:=1832) (l:=32) (by decide) (by decide) (by decide)).trans h.client)
  · exact (set.readEq g (i:=1864) (k:=32) (by decide)).trans
      ((f.readEq g (j:=1864) (l:=32) (by decide) (by decide) (by decide)).trans h.server)
  · exact (set.readEq g (i:=1944) (k:=48) (by decide)).trans
      ((f.readEq g (j:=1944) (l:=48) (by decide) (by decide) (by decide)).trans h.previous)
  · exact (set.readEq g (i:=1608) (k:=48) (by decide)).trans
      ((f.readEq g (j:=1608) (l:=48) (by decide) (by decide) (by decide)).trans h.current)
  · exact (set.readEq g (i:=1656) (k:=48) (by decide)).trans
      ((f.readEq g (j:=1656) (l:=48) (by decide) (by decide) (by decide)).trans h.tx)
  · exact (set.readEq g (i:=1896) (k:=48) (by decide)).trans next
  · rw [set.toggled,f.phaseEq g (by decide),h.count]
    rfl

#print axioms Active.finish
end Quic.KeyUpdate
