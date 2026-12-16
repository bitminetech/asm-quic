import Proofs.QuicRefLostX86Rewind
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}


def pnPrefix (a : Invocation os) :=
  let p := buffers a
  openTrace p (frameRef a) (tag a) ++ (spaceSetup p ++ [callEvent p .space])

def afterDiscard (a : Invocation os) :=
  let p := buffers a
  if discarded a then returnTrace p else
    retryRead p (frameRef a) ++ earlierTrace p (spacePtr a) ++ afterCompare a

def pnSuffix (a : Invocation os) :=
  let p := buffers a
  resolveTrace p ++ discardTrace p (spacePtr a) ++ afterDiscard a

theorem discard_outcome (e : Loaded l a) (targets : Targets (buffers a)) (h : Crypto a s)
    (pc : AtSite a s (if discarded a then 282 else 79))
    (kind : route (tag a) = .crypto) :
    let p := buffers a
    ∃ t, Steps p.entry (afterDiscard a) s t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  rw [crypto_effect kind]
  by_cases gone : discarded a = true
  · rw [if_pos gone] at pc
    obtain ⟨t,path,ret,mem⟩ := return_run e targets h.toControl pc
    refine ⟨t,by simpa only [afterDiscard,if_pos gone] using path,ret,?_⟩
    rw [if_pos gone]
    unfold arena
    rw [mem]
    exact h.view e
  · rw [if_neg gone] at pc
    obtain ⟨u,step,ready⟩ := retry_read e targets h pc
    obtain ⟨v,test,cmp⟩ := earlier_run e targets ready
    obtain ⟨t,store,ret,eff⟩ := finish_compare e targets cmp
    refine ⟨t,?_,ret,?_⟩
    · simpa only [afterDiscard,if_neg gone] using (step.append test).append store
    · rw [if_neg gone];exact eff

theorem crypto_run (e : Loaded l a) (z : SpaceEnv a d)
    (targets : Targets (buffers a)) (kind : route (tag a) = .crypto) :
    let p := buffers a
    ∃ s u t, Steps p.entry (pnPrefix a) a.initial s ∧ Launched a .space s ∧
      SpaceRun (d.load .space) s (pnTrace a) u ∧ (pnTrace a).length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a) ∧ Steps p.entry (pnSuffix a) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨r,path,land⟩ := dispatch kind e targets
  obtain ⟨s,setup,start⟩ := space_start e targets land
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,resolve,h,pc⟩ := resolve_run e targets (ev.found e start)
  obtain ⟨w,test,c,here⟩ := discard_run e targets h pc
  obtain ⟨t,tail,ret,eff⟩ := discard_outcome e targets c here kind
  exact ⟨s,u,t,path.append setup,start.toLaunched,run,len,safe,(resolve.append test).append tail,ret,eff⟩

end Quic.RefLost.X86_64
