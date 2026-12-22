import Proofs.QuicKeyUpdateStage

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

structure Rotated (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  previous : read p 1944 48 t = read p 1608 48 m
  current : read p 1608 48 t = read p 1896 48 m
  client : read p 1832 32 t = updated (input p m) .client
  server : read p 1864 32 t = updated (input p m) .server
  hp : read p 1688 16 t = read p 1688 16 m
  count : phase p t = phase p m
  frame : Framed lo n p m t

theorem Copied.before {src : Addr} (h : Copied lo n p src i k t u) (f : Outside lo n m t)
    (s : Span lo n src k) : Copied lo n p src i k m u :=
  ⟨h.data.trans (f.readEq s),h.frame.before f⟩

theorem Copied.after {src : Addr} (h : Copied lo n p src i k m t) (f : Outside lo n t u)
    (s : Span lo n (field p i) k) : Copied lo n p src i k m u :=
  ⟨(f.readEq s).trans h.data,h.frame.after f⟩

theorem pair {b₁ b₂ : Addr} {k₁ k₂ : Nat} {r s w : Reader}
    (g : Buffers lo n p) (l : Constants p m)
    (save : Copied lo n p (p.conn+1608) 1944 48 m r)
    (move : Copied lo n p (p.conn+1896) 1608 48 r s)
    (c₁ : Covers lo n b₁ k₁) (first : Quic.ExpandLabel.Post b₁ k₁ (expand p .client) s u)
    (copy₁ : Copied lo n p p.tmp 1832 32 u t)
    (c₂ : Covers lo n b₂ k₂) (second : Quic.ExpandLabel.Post b₂ k₂ (expand p .server) t v)
    (copy₂ : Copied lo n p p.tmp 1864 32 v w) : Rotated lo n p m w := by
  have a := save.frame
  have b := move.frame
  have pre := (a.framed g (by decide) (by decide)).trans (b.framed g (by decide) (by decide))
  obtain ⟨client,c⟩ := rotate g c₁ .client (pre.constants g l) first copy₁
  change Change lo n p 1832 32 s t at c
  have mid := pre.trans (c.framed g (by decide) (by decide))
  obtain ⟨server,d⟩ := rotate g c₂ .server (mid.constants g l) second copy₂
  change Change lo n p 1864 32 t w at d
  have saved : read p 1944 48 r = read p 1608 48 m := save.data
  have moved : read p 1608 48 s = read p 1896 48 r := move.data
  have cl : read p 1832 32 t = updated (input p s) .client := client
  have sv : read p 1864 32 w = updated (input p t) .server := server
  refine ⟨?_,?_,?_,?_,?_,?_,mid.trans (d.framed g (by decide) (by decide))⟩
  · rw [d.readEq g (j:=1944) (l:=48) (by decide) (by decide) (by decide),
      c.readEq g (j:=1944) (l:=48) (by decide) (by decide) (by decide),
      b.readEq g (j:=1944) (l:=48) (by decide) (by decide) (by decide),
      saved]
  · rw [d.readEq g (j:=1608) (l:=48) (by decide) (by decide) (by decide),
      c.readEq g (j:=1608) (l:=48) (by decide) (by decide) (by decide),
      moved,
      a.readEq g (j:=1896) (l:=48) (by decide) (by decide) (by decide)]
  · rw [d.readEq g (j:=1832) (l:=32) (by decide) (by decide) (by decide),
      cl]
    apply updatedEq
    change read p 1832 32 s = read p 1832 32 m
    rw [b.readEq g (j:=1832) (l:=32) (by decide) (by decide) (by decide),
      a.readEq g (j:=1832) (l:=32) (by decide) (by decide) (by decide)]
  · rw [sv]
    apply updatedEq
    change read p 1864 32 t = read p 1864 32 m
    rw [c.readEq g (j:=1864) (l:=32) (by decide) (by decide) (by decide),
      b.readEq g (j:=1864) (l:=32) (by decide) (by decide) (by decide),
      a.readEq g (j:=1864) (l:=32) (by decide) (by decide) (by decide)]
  · rw [d.readEq g (j:=1688) (l:=16) (by decide) (by decide) (by decide),
      c.readEq g (j:=1688) (l:=16) (by decide) (by decide) (by decide),
      b.readEq g (j:=1688) (l:=16) (by decide) (by decide) (by decide),
      a.readEq g (j:=1688) (l:=16) (by decide) (by decide) (by decide)]
  · rw [d.phaseEq g (by decide),c.phaseEq g (by decide),b.phaseEq g (by decide),
      a.phaseEq g (by decide)]

#print axioms pair
end Quic.KeyUpdate
