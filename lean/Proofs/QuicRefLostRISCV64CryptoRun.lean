import Proofs.QuicRefLostRISCV64Rewind
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}


def pnPrefix (a : Invocation) :=
  let p := buffers a
  openTrace p (frameRef a) (tag a) ++ (spaceSetup p ++ [callEvent p .space])

def afterDiscard (a : Invocation) :=
  let p := buffers a
  if discarded a then returnTrace p else
    retryRead p (frameRef a) ++ earlierTrace p (spacePtr a) ++ afterCompare a

def pnSuffix (a : Invocation) :=
  let p := buffers a
  resolveTrace p ++ discardTrace p (spacePtr a) ++ afterDiscard a

theorem discard_outcome (e : Loaded l a) (h : Crypto a s)
    (pc : AtSite a s (if discarded a then 246 else 78))
    (kind : route (tag a) = .crypto) :
    let p := buffers a
    ∃ t, Steps p.entry (afterDiscard a) s t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  rw [crypto_effect kind]
  by_cases gone : discarded a = true
  · rw [if_pos gone] at pc
    obtain ⟨t,path,ret,mem⟩ := return_run e h.toControl pc h.scratch.temps
    refine ⟨t,by simpa only [afterDiscard,if_pos gone] using path,ret,?_⟩
    rw [if_pos gone]
    unfold arena
    rw [mem]
    exact h.view e
  · rw [if_neg gone] at pc
    obtain ⟨u,step,ready⟩ := retry_read e h pc
    obtain ⟨v,test,cmp⟩ := earlier_run e ready
    obtain ⟨t,store,ret,eff⟩ := finish_compare e cmp
    refine ⟨t,?_,ret,?_⟩
    · simpa only [afterDiscard,if_neg gone] using (step.append test).append store
    · rw [if_neg gone];exact eff

theorem crypto_run (e : Loaded l a) (z : SpaceEnv a d)
    (scratch : Scratch a.initial) (kind : route (tag a) = .crypto) :
    let p := buffers a
    ∃ s u t, Steps p.entry (pnPrefix a) a.initial s ∧ Launched a .space s ∧
      SpaceRun a (d.load .space) s (pnTrace a) u ∧ (pnTrace a).length ≤ 7 ∧
      Space.Registered.Footprint .linuxRV (pnKey a) ∧ Steps p.entry (pnSuffix a) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨r,path,land⟩ := dispatch kind e scratch
  obtain ⟨s,setup,start⟩ := space_start e land
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,resolve,h,pc⟩ := resolve_run e (ev.found e start)
  obtain ⟨w,test,c,here⟩ := discard_run e h pc
  obtain ⟨t,tail,ret,eff⟩ := discard_outcome e c here kind
  exact ⟨s,u,t,path.append setup,start.toLaunched,run,len,safe,(resolve.append test).append tail,ret,eff⟩

end Quic.RefLost.RISCV64
