import Expected.QuicMaybeKeyUpdateMemory
import Proofs.QuicKeyUpdateFinish
import Proofs.QuicMaybeKeyUpdateReference

namespace Quic.MaybeKeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
open Quic.KeyUpdate (Args Outside role phase input field read writable)
variable {lo a b st conn : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference


theorem Bounds.part (g : Bounds lo n conn st) (fit : i+k ≤ 2520) (nonempty : 0 < k) :
    Span lo n (atByte conn i) k :=
  slice g.connection (by omega) fit (Nat.le_refl n)

theorem Bounds.loc (g : Bounds lo n conn st) (hi : i < 2520) :
    (atByte conn i).toNat = conn.toNat+i := pos g.connection.bound hi

theorem Bounds.insideField (g : Bounds lo n conn st) (fit : i+k ≤ 2520)
    (nonempty : 0 < k) (w : within (atByte conn i) k a) : within conn 2520 a := by
  have := g.loc (i:=i) (by omega)
  unfold within at *
  omega

theorem Bounds.clockSpan (g : Bounds lo n conn st) :
    Span lo n (st+208) 8 :=
  slice (i:=208) (k:=8) g.state (by decide) (by decide) (Nat.le_refl n)

theorem Bounds.writes (g : Bounds lo n p.conn st) (w : writable p a) : within p.conn 2520 a := by
  rcases w with w|w|w
  · exact g.insideField (i:=1608) (k:=96) (by decide) (by decide) w
  · exact g.insideField (i:=1832) (k:=176) (by decide) (by decide) w
  · exact g.insideField (i:=2016) (k:=8) (by decide) (by decide) w

theorem Bounds.locClock (g : Bounds lo n conn st) :
    (st+208).toNat = st.toNat+208 := pos g.state.bound (i:=208) (by decide)

theorem Bounds.clockInside (g : Bounds lo n conn st) (w : within (st+208) 8 a) :
    within st 216 a := by
  have := g.locClock
  unfold within at *
  omega

theorem keyWord (g : Bounds lo n p.conn st) (h : Quic.KeyUpdate.Framed lo n p m t)
    (fit : i+8 ≤ 2520) (keep : i+8 ≤ 1608 ∨ 2024 ≤ i) :
    read64 t (atByte p.conn i) = read64 m (atByte p.conn i) := by
  have span := g.part fit (by decide)
  have w1 : (p.conn+1608).toNat = p.conn.toNat+1608 := g.loc (i:=1608) (by decide)
  have w2 : (p.conn+1832).toNat = p.conn.toNat+1832 := g.loc (i:=1832) (by decide)
  have w3 : (p.conn+2016).toNat = p.conn.toNat+2016 := g.loc (i:=2016) (by decide)
  have := g.loc (i:=i) (by omega)
  apply Quic.InstallKeys.wordSame
  intro j hj
  have := inside span.bound hj
  apply h _ (span.away hj)
  unfold writable
  unfold within at *
  omega

theorem clockEq (g : Bounds lo n p.conn st) (h : Quic.KeyUpdate.Framed lo n p m t) :
    clock p.conn st t = clock p.conn st m := by
  have same : read64 t (st+208) = read64 m (st+208) := by
    apply Quic.InstallKeys.wordSame
    intro i hi
    apply h _ (g.clockSpan.away hi)
    exact fun w => g.separate _ (g.writes w) (g.clockInside (inside g.clockSpan.bound hi))
  unfold clock
  rw [Clock.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact keyWord g h (i:=1344) (by decide) (by decide)
  · exact same
  · exact keyWord g h (i:=2272) (by decide) (by decide)
  · exact keyWord g h (i:=2280) (by decide) (by decide)
  · exact keyWord g h (i:=2096) (by decide) (by decide)
  · exact keyWord g h (i:=2296) (by decide) (by decide)

theorem inputEq (g : Bounds lo n p.conn st) (h : Outside lo n m t) : input p t = input p m := by
  unfold input
  rw [Quic.KeyUpdate.Input.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact keyWord g (h.framed p) (i:=16) (by decide) (by decide)
  · apply Quic.InstallKeys.wordSame
    exact fun _ hi => h _ ((g.part (i:=1992) (k:=8) (by decide) (by decide)).away hi)
  · exact h.readEq (g.part (i:=1832) (k:=32) (by decide) (by decide))
  · exact h.readEq (g.part (i:=1864) (k:=32) (by decide) (by decide))
  · exact h.readEq (g.part (i:=1608) (k:=48) (by decide) (by decide))
  · exact h.readEq (g.part (i:=1896) (k:=48) (by decide) (by decide))
  · exact h.readEq (g.part (i:=1688) (k:=16) (by decide) (by decide))

end Quic.MaybeKeyUpdate
