import Proofs.QuicConnTellRecord
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (written wordAt submem subvalid)

structure Details (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) : Prop where
  handle : HandleData b m q
  tag : wordAt m (b.connection+24) = q.tag
  role : wordAt m (b.connection+16) = q.role
  socket : wordAt m (b.connection+32) = q.socket
  key : wordAt m (b.connection+2384) = BitVec.ofNat 64 q.key.length
  small : q.key.length ≤ 128
  reason : wordAt m (b.connection+88) = q.reason
  error : wordAt m (b.connection+80) = q.error
  flags : wordAt m (b.connection+72) = c.flags

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {slots : List (Nat × Address)}
    {v w : Address} {count n : Nat}

theorem Inputs.details (h : Inputs b m xs tx) (g : Geometry p b)
    (rq : readRequest b m = q) (cur : readCursor b m = c) : Details b m q c := by
  subst q c
  have bank := Installed.start p b m
  refine ⟨h.data g,bank.connField g (d := 24) (by decide),bank.connField g (d := 16) (by decide),
    bank.connField g (d := 32) (by decide),?_,h.key,bank.connField g (d := 88) (by decide),
    bank.connField g (d := 80) (by decide),bank.connField g (d := 72) (by decide)⟩
  refine (bank.connField g (d := 2384) (by decide)).trans ?_
  simp only [readRequest,slice,List.length_map,List.length_range,StreamTell.Registered.read64At]

theorem Details.state (h : Details b m q c) (g : Geometry p b)
    (eq : ∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat) : Details b t q c := by
  have same (d : Nat) (fit : d+8 ≤ 2520) :
      wordAt t (b.connection+BitVec.ofNat 64 d) = wordAt m (b.connection+BitVec.ofNat 64 d) :=
    sameWord g.state (g.connRead fit (by decide)) eq
  exact ⟨h.handle.preserve g eq,(same 24 (by decide)).trans h.tag,(same 16 (by decide)).trans h.role,
    (same 32 (by decide)).trans h.socket,(same 2384 (by decide)).trans h.key,h.small,
    (same 88 (by decide)).trans h.reason,(same 80 (by decide)).trans h.error,(same 72 (by decide)).trans h.flags⟩

theorem Details.installed (h : Details b m q c) (g : Geometry p b)
    (bank : Installed p b m t slots) : Details b t q c := h.state g (bank.state g)

theorem Details.post (h : Details b m q c) (g : Geometry p b) (kind : Address) (count n : Nat) :
    Details b (posted b m kind count n) q c :=
  h.state g fun x hit => postedOutside x ((List.pairwise_cons.mp g.apart).1 _ (by simp) x hit)

theorem Details.store (h : Details b m q c) (g : Geometry p b) (dst : inside b.list v 8) (w : Address) :
    Details b (written m v w) q c :=
  h.state g fun x hit => writeListOutside dst w x ((List.pairwise_cons.mp g.apart).1 _ (by simp) x hit)

theorem Details.copy (h : Details b m q c) (g : Geometry p b) {r : Move}
    (room : PayloadRoom b r n) : Details b (copiedBytes r n m) q c := by
  apply h.state g
  intro x hit
  have miss : ¬ (r.dst.toNat ≤ x.toNat ∧ x.toNat < r.dst.toNat+n) :=
    fun hx => (List.pairwise_cons.mp g.apart).1 _ (by simp) x hit (submem room.dst hx)
  exact if_neg miss

theorem Installed.updateFlags (bank : Installed p b m t slots) (g : Geometry p b)
    (store : u = written t (b.connection+72) w) :
    Installed p b (written m (b.connection+72) w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [written,HeapAlloc.Write.apply,bank.outside x away]
  · intro d val h
    refine (sameWord g.scratch (bank.aligned _ _ h).1 ?_).trans (bank.value _ _ h)
    intro x hx
    have miss : ¬ ((b.connection+72).toNat ≤ x.toNat ∧ x.toNat < (b.connection+72).toNat+8) :=
      fun hit => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) x
        (submem (g.connRead (d := 72) (n := 8) (by decide) (by decide)) hit)
        (submem (Geometry.scratchStack _ _) hx)
    exact if_neg miss

end Quic.ConnTell.Registered
