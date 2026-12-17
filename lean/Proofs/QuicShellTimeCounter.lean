import Expected.QuicShellTimeCounter
import Proofs.QuicShellNow
import Proofs.QuicShellTimeGeometry

namespace Quic.ShellTime
open Quic.Baseline
open Quic.Winsock (Arch)
open Quic.Put24.Contract (Load)

variable {b : Arch} {m : ShellNow.Model b} {k : ShellNow.Key} {s t : m.CPU}
  {sample : ShellNow.Reading} {l : Load b.profile}

theorem counterPossible (proof : m.Verified) (load : m.loaded l k s)
    (ok : ShellNow.Valid sample) :
    ∃ u, CounterRun m k s (.counter sample) u := by
  obtain ⟨_,u,f⟩ := proof l k s load
  obtain ⟨v,h⟩ := f.possible sample ok
  obtain ⟨x,g⟩ := f.resume sample ok v h
  obtain ⟨y,j⟩ := g.possible
  obtain ⟨z,last,out⟩ := g.finish y j
  exact ⟨z,⟨m.lead k,m.middle k,m.tail k,sample⟩,rfl,ok,u,v,x,y,f.path,f.pc,h,
    g.path,g.pc,j,last,out.pc⟩

theorem counterPost (proof : m.Verified) (load : m.loaded l k s)
    (run : CounterRun m k s (.counter sample) t) : m.Post k s sample t := by
  obtain ⟨h,eq,run⟩ := run
  cases eq
  exact (proof.all l k s h t load run).1

theorem counterTrace (proof : m.Verified) (load : m.loaded l k s) (h)
    (run : m.Run k s h t) :
    h.before = m.lead k ∧ h.between = m.middle k ∧ h.after = m.tail k ∧ m.Within k :=
  proof.plane l k s h t load run

variable {p : Key} {r : Routine}

theorem childBelow (g : Geometry r b.profile p) (depth : childReserve b ≤ p.reserve)
    {v} (hit : ((p.child r b).stack b).Contains v) :
    (p.stack r b.profile).Contains v ∧ v.toNat < (p.frame r b.profile).toNat := by
  have low := g.low
  have room := g.frame_nat
  have total := g.stack_nat
  change _ + (p.reserve + b.profile.stack + frameSize r b.profile) = _ at total
  unfold childReserve at depth
  have sp : (p.child r b).sp.toNat = (p.frame r b.profile).toNat - b.profile.stack :=
    sub_fit _ (by omega)
  have frame : ((p.child r b).frame b).toNat =
      (p.child r b).sp.toNat - ShellNow.frameSize b := sub_fit _ (by omega)
  have reserve : (p.child r b).reserve =
      p.reserve - (ShellNow.frameSize b + b.profile.stack) := rfl
  have base : ((p.child r b).stack b).base.toNat =
      ((p.child r b).frame b).toNat - ((p.child r b).reserve + b.profile.stack) :=
    sub_fit _ (by omega)
  have size : ((p.child r b).stack b).size =
      (p.child r b).reserve + b.profile.stack + ShellNow.frameSize b := rfl
  unfold Region.Contains at hit ⊢
  rw [g.stack_nat]
  omega

end Quic.ShellTime
