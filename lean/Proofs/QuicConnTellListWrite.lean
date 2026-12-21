import Proofs.QuicConnTellBranch
import Expected.QuicConnTellConnCall
import Proofs.QuicConnTellHandleData

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (written submem wordAt)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address} {q : Request}

def handleCall (closing : Bool) : Call := if closing then .closeConn else .openConn

theorem connIndex (closing : Bool) (p : Profile) :
    (handleCall closing).index p = connSite p closing := by cases closing <;> rfl

theorem handleKind (closing : Bool) : (handleCall closing).kind = .connHandle := by
  cases closing <;> rfl

theorem writeListOutside (dst : inside b.list v 8) (w : Address)
    (x : Address) (away : ¬ b.list.Contains x) : written m v w x.toNat = m x.toNat := by
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
    fun h => away (submem dst h)
  exact if_neg miss

theorem HandleData.writeList (data : HandleData b m q) (g : Geometry p b)
    (dst : inside b.list v 8) (w : Address) : HandleData b (written m v w) q :=
  data.preserve g fun x state => writeListOutside dst w x
    ((List.pairwise_cons.mp g.apart).1 _ (by simp) x state)

theorem Installed.writeList (bank : Installed p b m t slots) (g : Geometry p b)
    (dst : inside b.list v 8) (store : u = written t v w) :
    Installed p b (written m v w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [written,HeapAlloc.Write.apply,bank.outside x away]
  · intro d val h
    refine (sameWord g.scratch (bank.aligned _ _ h).1 ?_).trans (bank.value _ _ h)
    intro x hx
    apply writeListOutside dst w
    intro present
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
      x present (submem (Geometry.scratchStack _ _) hx)

end Quic.ConnTell.Registered
