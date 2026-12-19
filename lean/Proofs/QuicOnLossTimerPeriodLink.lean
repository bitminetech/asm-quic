import Proofs.QuicOnLossTimerBinding
import Proofs.QuicOnLossTimerSaving
import Expected.QuicPTOPeriodUncappedBaseline
import Proofs.QuicOnLossTimerSpaceLink
import Proofs.QuicStreamFreeSaved

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



def periodProfile : Profile → PTOPeriodUncapped.Linked.Profile
  | .linuxX86 => .linuxX86
  | .linuxArm => .linuxArm
  | .linuxRV => .linuxRV
  | .windowsX86 => .windowsX86
  | .windowsArm => .windowsArm
  | .macosX86 => .macosX86
  | .macosArm => .macosArm

open PTOPeriodUncapped.Registered (Site LoadedCall)

def periodSite (pr : Profile) : Site :=
  (PTOPeriodUncapped.Registered.incoming (periodProfile pr))[4]?.getD ⟨0,[],[]⟩

def periodBlock (pr : Profile) : Address × List UInt8 :=
  let q := periodSite pr
  ((callSite pr 5).edge.site,q.call ++ q.continuation)

theorem periodFacts (pr : Profile) :
    (callSite pr 5).kind = .period ∧
    (callSite pr 5).edge.site.toNat = (callSite pr 5).entry.toNat + (periodSite pr).offset ∧
    (periodSite pr) ∈ PTOPeriodUncapped.Registered.incoming (periodProfile pr) ∧ partOf pr (periodBlock pr) = true ∧
    (callSite pr 5).entry.toNat + (periodSite pr).offset + (periodBlock pr).2.length ≤ 2^64 := by
  have mem : periodSite pr ∈ PTOPeriodUncapped.Registered.incoming (periodProfile pr) := by
    cases pr <;> (iterate 4 apply List.mem_cons_of_mem) <;> exact List.mem_cons_self
  cases pr <;> exact ⟨rfl,rfl,mem,by decide +kernel,by decide +kernel⟩

theorem Geometry.work (g : Geometry pr p) : Cell pr p (p.work pr) := by
  apply g.cell (work_eq p pr) <;> cases pr <;> decide

theorem Geometry.workNext (g : Geometry pr p) : Cell pr p (p.work pr + 8) := by
  apply g.cell (d := workOffset pr + 8)
  · rw [work_eq,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · cases pr <;> decide
  · cases pr <;> decide

theorem Bound.period_linked (h : Bound l d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    ∃ q : PTOPeriodUncapped.Registered.Load (periodProfile pr),
      q.base = p.child .period ∧ q.returnPC = p.resume pr 5 ∧
      LoadedCall q read (p.work pr + 8) := by
  obtain ⟨kind,site,mem,fit,nw⟩ := periodFacts pr
  obtain ⟨valid,_,st,bytes⟩ := h.covered g 5 im _ fit
  have pc : (d 5).actualCall = (periodBlock pr).1 + (d 5).slide := by
    rw [(d _).callIdentity,(h.links 5).2.1];rfl
  have rel : (d 5).actualCall.toNat = (d 5).actualEntry.toNat + (periodSite pr).offset := by
    have e := (d 5).entryNoWrap
    have c := (d 5).callNoWrap
    rw [(h.links 5).1] at e
    rw [(h.links 5).2.1] at c
    omega
  have run : (d 5).actualCall.toNat + (periodBlock pr).2.length ≤ 2^64 := by
    rw [pc];exact valid
  let q : PTOPeriodUncapped.Registered.Load (periodProfile pr) :=
    ⟨(d 5).linkedEntry,periodSite pr,mem,(d 5).slide,by
       have slide := (d 5).pageSlide
       cases pr <;> exact slide,by
       intro fixed
       apply (d 5).elfFixed
       cases pr <;> first | decide | contradiction,by
       rw [(h.links 5).1];exact nw,by
       rw [← (d 5).entryIdentity,← rel];exact run⟩
  have call : q.callPC = (d 5).actualCall := by
    change (d 5).linkedEntry + (d 5).slide + BitVec.ofNat 64 (periodSite pr).offset = _
    rw [← (d 5).entryIdentity]
    apply BitVec.eq_of_toNat_eq
    rw [rel,BitVec.toNat_add,BitVec.toNat_ofNat]
    have lim := BitVec.isLt (d 5).actualCall
    rw [rel] at lim
    rw [Nat.mod_eq_of_lt (show (periodSite pr).offset < 2^64 by omega),Nat.mod_eq_of_lt lim]
  refine ⟨q,?_,?_,?_⟩
  · rw [← kind,h.located.child,(d 5).entryIdentity];rfl
  · rw [PTOPeriodUncapped.Registered.Load.returnPC,call,← resume h.links h.located h.entry]
    cases pr <;> rfl
  · unfold LoadedCall
    rw [call,pc]
    refine ⟨?_,bytes⟩
    intro i hi j hj eq
    have hit := offset_in g.stack g.workNext.read hj
    rw [← eq] at hit
    exact st _ hit (offset_in valid (a := (periodBlock pr).1 + (d 5).slide)
      (w := (periodBlock pr).2.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)

end Quic.OnLossTimer.Registered
