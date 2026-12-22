import Proofs.QuicKeyUpdatePair

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

structure Active (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  previous : read p 1944 48 t = read p 1608 48 m
  current : read p 1608 48 t = read p 1896 48 m
  client : read p 1832 32 t = updated (input p m) .client
  server : read p 1864 32 t = updated (input p m) .server
  tx : read p 1656 48 t = transmit (input p m)
  count : phase p t = phase p m
  frame : Framed lo n p m t

theorem split48 (p : Args) (i : Nat) (m : Reader) :
    read p i 48 m = read p i 32 m ++ read p (i+32) 16 m := by
  unfold read field
  rw [show 48 = 32+16 by decide,collect_split,Quic.HkdfExtract.plus]

theorem Rotated.after (h : Rotated lo n p m t) (g : Buffers lo n p)
    (f : Outside lo n t u) : Rotated lo n p m u := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.frame.trans (f.framed p)⟩
  · exact (f.readEq (g.span (i:=1944) (k:=48) (by decide) (by decide))).trans h.previous
  · exact (f.readEq (g.span (i:=1608) (k:=48) (by decide) (by decide))).trans h.current
  · exact (f.readEq (g.span (i:=1832) (k:=32) (by decide) (by decide))).trans h.client
  · exact (f.readEq (g.span (i:=1864) (k:=32) (by decide) (by decide))).trans h.server
  · exact (f.readEq (g.span (i:=1688) (k:=16) (by decide) (by decide))).trans h.hp
  · refine Eq.trans ?_ h.count
    apply Quic.InstallKeys.wordSame
    exact fun _ hz => f _ ((g.span (i:=1992) (k:=8) (by decide) (by decide)).away hz)

theorem Rotated.own (h : Rotated lo n p m t) :
    Quic.DeriveKeys.secret (derive p m) t = KeyUpdate.own (input p m) := by
  change collect t (ownSlot p m) 32 =
    if role p m = 0 then updated (input p m) .client else updated (input p m) .server
  unfold ownSlot
  split
  · exact h.client
  · exact h.server

theorem Rotated.activate (h : Rotated lo n p m t) (g : Buffers lo n p)
    (c : Covers lo n b child)
    (run : Quic.DeriveKeys.Post b child (derive p m) t u)
    (restore : read p 1688 16 v = read p 1688 16 t)
    (keep : Change lo n p 1688 16 u v) : Active lo n p m v := by
  obtain ⟨output,frame⟩ := run
  rw [h.own,Quic.DeriveKeys.length] at output frame
  change read p 1656 48 u = Quic.DeriveKeys.reference (KeyUpdate.own (input p m)) at output
  have f : Change lo n p 1656 48 t u :=
    fun a far w => frame a (fun x => far (c a x)) w
  have both : Change lo n p 1656 48 t v := by
    intro a far off
    have := g.loc (i:=1656) (by decide)
    have := g.loc (i:=1688) (by decide)
    exact (keep a far (by unfold within at *;omega)).trans (f a far off)
  refine ⟨?_,?_,?_,?_,?_,(both.phaseEq g (by decide)).trans h.count,
    h.frame.trans (both.framed g (by decide) (by decide))⟩
  · exact (both.readEq g (j:=1944) (l:=48) (by decide) (by decide) (by decide)).trans h.previous
  · exact (both.readEq g (j:=1608) (l:=48) (by decide) (by decide) (by decide)).trans h.current
  · exact (both.readEq g (j:=1832) (l:=32) (by decide) (by decide) (by decide)).trans h.client
  · exact (both.readEq g (j:=1864) (l:=32) (by decide) (by decide) (by decide)).trans h.server
  · change read p 1656 48 v = (Quic.DeriveKeys.reference (KeyUpdate.own (input p m))).take 32 ++ read p 1688 16 m
    rw [split48,show 1656+32 = 1688 by decide,restore,h.hp,← output,split48,
      keep.readEq g (j:=1656) (l:=32) (by decide) (by decide) (by decide),
      List.take_left' (show (read p 1656 32 u).length = 32 from collect_size _ _ _)]

theorem Active.upcoming (h : Active lo n p m t) (g : Buffers lo n p) :
    Quic.NextRxKeys.input (nextArgs p) t = KeyUpdate.upcoming (input p m) := by
  have hp : read p 1640 16 t = ((read p 1896 48 m).drop 32).take 16 := by
    rw [← h.current,split48,List.drop_left' (show (read p 1608 32 t).length = 32 from collect_size _ _ _)]
    exact (List.take_of_length_le (show (read p 1640 16 t).length ≤ 16 by
      simp [read,collect_size])).symm
  change Quic.NextRxKeys.Input.mk (role p t) (read p 1832 32 t) (read p 1864 32 t)
    (read p 1640 16 t) = _
  rw [hp,h.client,h.server,h.frame.roleEq g]
  rfl

#print axioms Rotated.activate
#print axioms Active.upcoming
end Quic.KeyUpdate
