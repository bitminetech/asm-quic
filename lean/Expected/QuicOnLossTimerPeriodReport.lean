import Expected.QuicOnLossTimerPeriodTrace
import Expected.QuicOnLossTimerContract

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.PTOPeriodUncapped.Registered (Target Public steps Allowed Within AccessPolicy)

def periodKey (p : Profile) (b : Buffers) (v : PTOPeriodUncapped.PublicWords) : Public :=
  ⟨b.child .period,b.entry + BitVec.ofNat 64
    (match p with
    | .linuxArm | .macosArm | .windowsArm => 252
    | .linuxRV => 184
    | _ => 256),⟨b.connection,b.work p,b.work p + 8⟩,v,
    if p.stack = 0 then none else some (b.childSP p)⟩

structure PeriodReport {pr : PTOPeriodUncapped.Linked.Profile} (m : Target pr)
    (key : Public) (s : m.State) (es : List PTOPeriodUncapped.Event) (t : m.State) : Prop where
  admitted : ∃ q, m.entry q s
  publicView : m.publicView s = key
  trace : es = m.trace s
  fetched : m.fetched s es t
  size : es.length ≤ steps pr
  bounds : ∀ e ∈ es, Allowed key.args key.returnAddressSlot e ∧
    ∀ policy : AccessPolicy key.args key.returnAddressSlot, Within policy e
  mem : m.memory t = m.referenceMemory s
  returned : m.returned s t

end Quic.OnLossTimer.Registered
