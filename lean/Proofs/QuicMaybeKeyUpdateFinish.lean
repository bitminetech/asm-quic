import Proofs.QuicMaybeKeyUpdateFrame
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


theorem Timer.stable (h : Timer lo n conn st m t) (g : Bounds lo n conn st)
    (fit : i+k ≤ 2008 ∨ (i = 2016 ∧ k = 8)) (hj : j < k) :
    t (atByte (atByte conn i) j) = m (atByte (atByte conn i) j) := by
  have first : (conn+2024).toNat = conn.toNat+2024 := g.loc (i:=2024) (by decide)
  have prev : (conn+2008).toNat = conn.toNat+2008 := g.loc (i:=2008) (by decide)
  have span := g.part (i:=i) (k:=k) (by omega) (by omega)
  have := g.loc (i:=i) (by omega)
  have := inside span.bound hj
  apply h.frame _ (span.away hj)
  unfold timerWrites
  unfold within at *
  omega

theorem Timer.bytes (h : Timer lo n conn st m t) (g : Bounds lo n conn st)
    (fit : i+k ≤ 2008) :
    collect t (atByte conn i) k = collect m (atByte conn i) k :=
  collect_eq (fun _ hj => h.stable g (.inl fit) hj)

theorem Timer.word (h : Timer lo n conn st m t) (g : Bounds lo n conn st)
    (fit : i+8 ≤ 2008 ∨ i = 2016) :
    read64 t (atByte conn i) = read64 m (atByte conn i) :=
  Quic.InstallKeys.wordSame (fun _ hj => h.stable g (k:=8) (by omega) hj)

theorem unchanged (h : Outside lo n m t) (no : ¬due (gate p.conn st m)) :
    Post lo n p st m t := by
  unfold Post
  rw [(skipped _ _ _).mpr no]
  exact h

theorem applied (g : Bounds lo n p.conn st) (yes : due (gate p.conn st m))
    (before : Outside lo n m t) (space : Quic.KeyUpdate.Covers lo n a child)
    (rotate : Quic.KeyUpdate.Post a child p t u)
    (middle : Outside lo n u v) {out : Reader}
    (timer : Timer lo n p.conn st v out) : Post lo n p st m out := by
  have frame : Quic.KeyUpdate.Framed lo n p m v :=
    fun x f w => (middle x f).trans ((rotate.frame x (fun h => f (space x h)) w).trans (before x f))
  unfold Post
  rw [started _ _ _ yes,← inputEq g before,← clockEq g frame]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,timer.first,timer.untilEq,?_⟩
  · exact (timer.bytes g (i:=1832) (k:=32) (by decide)).trans
      ((middle.readEq (g.part (i:=1832) (k:=32) (by decide) (by decide))).trans rotate.client)
  · exact (timer.bytes g (i:=1864) (k:=32) (by decide)).trans
      ((middle.readEq (g.part (i:=1864) (k:=32) (by decide) (by decide))).trans rotate.server)
  · exact (timer.bytes g (i:=1944) (k:=48) (by decide)).trans
      ((middle.readEq (g.part (i:=1944) (k:=48) (by decide) (by decide))).trans rotate.previous)
  · exact (timer.bytes g (i:=1608) (k:=48) (by decide)).trans
      ((middle.readEq (g.part (i:=1608) (k:=48) (by decide) (by decide))).trans rotate.rx)
  · exact (timer.bytes g (i:=1656) (k:=48) (by decide)).trans
      ((middle.readEq (g.part (i:=1656) (k:=48) (by decide) (by decide))).trans rotate.tx)
  · exact (timer.bytes g (i:=1896) (k:=48) (by decide)).trans
      ((middle.readEq (g.part (i:=1896) (k:=48) (by decide) (by decide))).trans rotate.nextRx)
  · refine (timer.word g (i:=1992) (by decide)).trans (Eq.trans ?_ rotate.toggled)
    apply Quic.InstallKeys.wordSame
    exact fun _ hi => middle _ ((g.part (i:=1992) (k:=8) (by decide) (by decide)).away hi)
  · refine (timer.word g (i:=2000) (by decide)).trans (Eq.trans ?_ rotate.firstPN)
    apply Quic.InstallKeys.wordSame
    exact fun _ hi => middle _ ((g.part (i:=2000) (k:=8) (by decide) (by decide)).away hi)
  · refine (timer.word g (i:=2016) (by decide)).trans (Eq.trans ?_ rotate.sent)
    apply Quic.InstallKeys.wordSame
    exact fun _ hi => middle _ ((g.part (i:=2016) (k:=8) (by decide) (by decide)).away hi)
  · intro x f w off
    exact (timer.frame x f off).trans (frame x f w)

#print axioms applied
end Quic.MaybeKeyUpdate
