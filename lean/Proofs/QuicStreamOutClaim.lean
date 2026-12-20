import Expected.QuicStreamOutMachine
import Proofs.QuicStreamOutWitness
import Proofs.QuicStreamOut
import Proofs.QuicPut24Contract

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem exampleAt (p : Profile) (m : Example.Mode) (v : Bool) :
    ExampleAt p (Example.expected m (Example.fill v)) := by
  obtain ⟨inc,res,loc,geo,inputs,loans,out⟩ := Example.witness p m v
  exact ⟨Example.parent p,Example.calls p,Example.layout p m,Example.memory m (Example.fill v),
    Example.incoming p,Example.headerLoan,Example.dataLoan,inc,rfl,rfl,res,loc,geo,inputs,loans,out⟩

theorem examples (p : Profile) : Examples p :=
  ⟨exampleAt p .sent true,exampleAt p .sent false,exampleAt p .replay true,
    exampleAt p .blocked true,exampleAt p .reset true,exampleAt p .invalid true⟩

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  index : StreamIndex.Registered.Footprint p (indexKey p (m.buffers g) (m.calls g))
  path : ∃ es, m.checked g es t ∧ cost (charge p) es ≤ budget (m.buffers g).q
  abi : m.abi g t
  status : m.status t = some 0
  delivery : Delivery (m.buffers g) (asByte (before m g)) (result m g)
    0 (asWord (m.memory g t)) (asByte (m.memory g t))
  keep : ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

theorem implements (calls : m.callees) (progress : Progress m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := fun l g t e h =>
    ⟨(post l g t e h).geometry,(post l g t e h).index,(post l g t e h).path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := fun l g t e h => ⟨(post l g t e h).status,(post l g t e h).delivery⟩
  have room : Limits m := by
    intro l g t e h
    have bounds : Accounting (m.buffers g).q (result m g) :=
      accounting _ _ _ _ _ _ (post l g t e h).geometry.slots
    exact ⟨bounds.room,bounds.slots,bounds.charged⟩
  have protect : Preserved m := fun l g t e h => (post l g t e h).keep
  have timing : ∀ price : Events m → Nat, Agrees m price := by
    intro price l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,congrArg price same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,room,ref,⟨protect,ref⟩,ref,⟨ref,room⟩,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc,examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨ref,acc⟩,acc,acc⟩

end Quic.StreamOut.Registered
