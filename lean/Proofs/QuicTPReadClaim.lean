import Expected.QuicTPReadMachine
import Proofs.QuicTPReadWitness
import Proofs.QuicTPReadCopyRoute
import Proofs.QuicPut24Contract

namespace Quic.TPRead.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

theorem examples (p : Profile) : Examples p := by
  intro i server good
  obtain ⟨_,res,loc,geo,valid,role,wire,result⟩ := Example.witness p i server good
  refine ⟨Example.parent p i,Example.calls p,Example.layout p i server good,Example.memory server,
    Example.incoming p i,?_,rfl,rfl,res,loc,geo,valid,role,?_⟩
  · exact List.getElem?_eq_getElem _
  · rw [incomingWire,wire];exact result

theorem cost_eq (log : List (Observation Trace)) : cost steps log = cost charge log := by
  have same : steps = charge := by
    funext x
    rcases x with es|⟨es|es⟩ <;> rfl
  rw [same]

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  valid : Valid (record m g)
  path : ∃ es, m.checked g es t ∧ cost steps es ≤ 240 * (input m g).length + 512
  abi : m.abi g t
  report : ∃ n : Nat, m.status t = some (BitVec.ofNat 64 n) ∧
    outcome (record m g) (view (m.memory g t) (m.buffers g).connection) (input m g) n ∧
    (n ≠ 0 → ∀ v : Address, ¬ ((m.buffers g).scratch p).Contains v →
      m.memory g t v.toNat = before m g v.toNat)
  frame : ∀ v : Address, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

theorem implements (calls : m.callees) (progress : Progress m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := by
    intro l g t e h
    have f := post l g t e h
    exact ⟨f.geometry,f.valid,f.path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := by
    intro l g t e h
    obtain ⟨n,status,⟨eq,bytes⟩,_⟩ := (post l g t e h).report
    rw [eq] at status
    exact ⟨status,(prefix_state bytes).trans (realizes _ _),rfl,bytes⟩
  have protect : Preserved m := by
    intro l g t e h v hv
    apply (post l g t e h).frame
    exact hv.elim id (acc l g t e h).1.inputProtected
  have rollback : Rollback m := by
    intro l g t e h bad
    obtain ⟨n,status,_,keep⟩ := (post l g t e h).report
    exact keep (by intro eq;subst n;exact bad status)
  have timing : ∀ charge : List (Observation ReaderTrace) → Nat, Agrees m charge := by
    intro charge l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,congrArg charge same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,ref,ref,⟨protect,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc,examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

end Quic.TPRead.Registered
