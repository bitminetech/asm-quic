import Proofs.QuicShellBindFlow

namespace Quic.ShellUDP.Bind
open Quic.Put24.Contract (Profile)

variable {a : Profile} {m : Model a} {p : Key} {s u : m.CPU} {e : ShellBind.Replies}
    {q : Query} {xs ys zs all : List Action} {P Q : m.CPU → Prop}

theorem Block.chain (pre : Segment (m.engine p e) p.ret s xs u)
    (call : Block m p u e q ys P)
    (plan : all = xs ++ ys ++ zs)
    (after : ∀ t, P t → ∃ v, Segment (m.engine p e) p.ret t zs v ∧ Q v) :
    Block m p s e q all Q := by
  intro qs rest post tail
  simp only [plan,List.append_assoc]
  apply pre.thenRun
  apply call
  intro t ht
  obtain ⟨v,run,out⟩ := after t ht
  exact run.thenRun (tail v out)

end Quic.ShellUDP.Bind
