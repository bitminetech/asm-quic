import Expected.QuicOnLossTimerTimer

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (codeRegions setup)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {k : ArmSite}

structure TimerImage (p : Buffers) (u : TimerPlacement d k)
    (read : Address → BitVec 8) (exec : Address → Prop) : Prop where
  areas : ∀ r ∈ codeRegions u.load, r.Valid ∧ r.Disjoint p.arena ∧ r.Disjoint (p.stack pr)
  text : SetLossTimer.RFC9002.Registered.Loaded read exec u.load.base
    (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile pr))
  branches : ∀ e ∈ Artifact.nested (timerProfile pr),
    let pc := Artifact.callPC (timerProfile pr) u.load.slide e
    let r := Region.mk pc (e.call ++ e.continuation).length
    r.Disjoint p.arena ∧ r.Disjoint (p.stack pr) ∧
      SetLossTimer.RFC9002.Registered.Loaded read exec pc (e.call ++ e.continuation)
  callerExec :
    let hdr := setup (timerProfile pr) u.load.site
    let pc := Artifact.callPC (timerProfile pr) u.load.slide u.load.site - BitVec.ofNat 64 hdr.length
    ∀ i < (hdr ++ u.load.site.call ++ u.load.site.continuation).length, exec (pc + BitVec.ofNat 64 i)

end Quic.OnLossTimer.Registered
