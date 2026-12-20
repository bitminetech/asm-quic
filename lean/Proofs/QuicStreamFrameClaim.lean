import Expected.QuicStreamFrameMachine
import Proofs.QuicStreamFrameWitness
import Proofs.QuicStreamFrameBounds
import Proofs.QuicPut24Contract

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem exampleAt (p : Profile) (m : Example.Mode) (v : Bool) :
    ExampleAt p (Example.expected m (Example.fill v)) := by
  obtain ⟨inc,res,loc,geo,inputs,out⟩ := Example.witness p m v
  exact ⟨Example.parent p,Example.calls p,Example.layout p m,Example.memory m (Example.fill v),
    Example.incoming p,inc,rfl,rfl,res,loc,geo,inputs,out⟩

theorem examples (p : Profile) : Examples p :=
  ⟨exampleAt p .sent true,exampleAt p .sent false,exampleAt p .blocked true,
    exampleAt p .short true,exampleAt p .invalid true⟩

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  path : ∃ es, m.checked g es t ∧ cost (charge p) es ≤ budget (m.buffers g).q
  abi : m.abi g t
  status : m.status t = some (BitVec.ofNat 64 (result m g).status)
  effect : Effect p (m.buffers g) (before m g) (m.memory g t) (result m g)

theorem implements (calls : m.callees) (progress : Progress m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := fun l g t e h => ⟨(post l g t e h).geometry,(post l g t e h).path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := fun l g t e h => ⟨(post l g t e h).status,(post l g t e h).effect.delivered⟩
  have room : Enough m := by
    intro l g t e h capacity
    have notSmall : (result m g).status ≠ 1 := sufficient _ _ _ capacity
    rw [(post l g t e h).status]
    intro eq
    apply notSmall
    have one : ∀ r : Result, BitVec.ofNat 64 r.status = 1 → r.status = 1 := by
      intro r
      cases r <;> simp [Result.status]
    exact one _ (Option.some.inj eq)
  have protect : Preserved m := fun l g t e h => (post l g t e h).effect.outside
  have rollback : Rollback m := by
    intro l g t e h bad
    have f := post l g t e h
    exact f.effect.rollback (fun zero => bad (by rw [f.status,zero];rfl))
  have timing : ∀ price : Events m → Nat, Agrees m price := by
    intro price l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,report,packet,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,report,packet,congrArg price same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,room,ref,⟨protect,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc,examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

end Quic.StreamFrame.Registered
