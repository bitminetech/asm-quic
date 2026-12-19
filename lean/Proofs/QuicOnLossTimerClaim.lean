import Proofs.QuicPut24Contract
import Expected.QuicOnLossTimerMachine

namespace Quic.OnLossTimer.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem Geometry.requestSafe {p : Profile} {b : Buffers} (g : Geometry p b)
    (v : Address) (h : b.input.Contains v) : untouched p b v := by
  have apart := (List.pairwise_cons.mp g.apart).1
  refine ⟨apart b.arena (by simp) v h,?_⟩
  intro k
  apply apart (b.stack p) (by simp) v h
  exact ⟨k.1,Nat.lt_of_lt_of_le k.2 (by
    simp only [Buffers.scratch,Buffers.stack]
    omega)⟩

variable {p : Profile} (m : Machine p)
structure Final (g : m.Guest) (t : m.State) : Prop where
  status : m.status t = some 0
  report : outcome (m.buffers g) (before m g) (m.memory g t) (m.work g)
  abi : m.abi g t
  frame : ∀ v : Address, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

theorem implements (calls : m.callees) (progress : Progress m) (acc : Covered m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have status : Across m (fun _ t => m.status t = some 0) := fun l g t e h => (post l g t e h).status
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := fun l g t e h => (post l g t e h).report
  have protect : Preserved m := by
    intro l g t e h v hv
    exact (post l g t e h).frame v (hv.elim id ((acc l g t e h).1.requestSafe v))
  have rollback : Rollback m := by
    intro l g t e h bad
    exact False.elim (bad (status l g t e h))
  have timing : ∀ charge : List (Observation m.Log) → Nat, Agrees m charge := by
    intro charge l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,congrArg charge same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨status,ref,ref,⟨protect,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

end Quic.OnLossTimer.Registered
