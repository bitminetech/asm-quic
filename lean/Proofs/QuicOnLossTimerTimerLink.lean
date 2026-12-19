import Expected.QuicOnLossTimerTimer
import Proofs.QuicOnLossTimerBinding

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (setup)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {k : ArmSite} {p : Buffers}

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem timerFacts (pr : Profile) (k : ArmSite) :
    (callSite pr k.index).entry = Artifact.entry (timerProfile pr) ∧
    (callSite pr k.index).edge.site = Artifact.callPC (timerProfile pr) 0 (timerSite pr k) ∧
    BitVec.ofNat 64 pr.callLength = PTOPeriod.Linked.callLength (timerProfile pr) ∧
    partOf pr (timerBlock pr k) = true := by
  cases k <;> cases pr <;> refine ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem timerKind (pr : Profile) (k : ArmSite) : (callSite pr k.index).kind = .timer := by
  cases k <;> cases pr <;> rfl

namespace TimerPlacement

theorem entry (u : TimerPlacement d k) (h : Bound l d p) : u.load.base = (d k.index).actualEntry := by
  unfold SetLossTimer.RFC9002.Registered.Load.base
  rw [u.slide,(d k.index).entryIdentity,(h.links k.index).1,(timerFacts pr k).1]

theorem call (u : TimerPlacement d k) (h : Bound l d p) :
    Artifact.callPC (timerProfile pr) u.load.slide u.load.site = (d k.index).actualCall := by
  rw [u.site,u.slide,(d k.index).callIdentity,(h.links k.index).2.1,(timerFacts pr k).2.1]
  unfold Artifact.callPC
  bv_omega

theorem link (u : TimerPlacement d k) (h : Bound l d p) : u.load.ret = continuation (d k.index) := by
  unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC continuation
  rw [u.call h,(timerFacts pr k).2.2.1]

theorem base (u : TimerPlacement d k) (h : Bound l d p) : u.load.base = p.child .timer := by
  rw [u.entry h,← h.located.child,timerKind]

theorem returns (u : TimerPlacement d k) (h : Bound l d p) :
    u.load.ret = p.resume pr k.index := by
  rw [u.link h,resume h.links h.located h.entry]

theorem caller (u : TimerPlacement d k) (h : Bound l d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    let pc := Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length
    let text := setup (timerProfile pr) u.load.site ++ u.load.site.call ++ u.load.site.continuation
    let r := Region.mk pc text.length
    r.Valid ∧ p.arena.Disjoint r ∧ (p.stack pr).Disjoint r ∧ readsImage read pc text := by
  have eq : Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length =
      (timerBlock pr k).1 + (d k.index).slide := by
    rw [u.site,u.slide]
    unfold timerBlock Artifact.callPC
    dsimp only
    bv_omega
  dsimp only
  rw [eq,u.site]
  exact h.covered g k.index im (timerBlock pr k) (timerFacts pr k).2.2.2

end TimerPlacement
end Quic.OnLossTimer.Registered
