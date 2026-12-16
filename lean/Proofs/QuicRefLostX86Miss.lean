import Proofs.QuicRefLostX86Simple
import Proofs.QuicRefLostX86Select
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

theorem miss_run (e : Loaded l a) (z : FindEnv a d) (targets : Targets (buffers a))
    {mask : Address} (tracked : route (tag a) = .lookup mask) (miss : answer a = 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ returnTrace p) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,path,start,held⟩ := prefix_run e targets tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,_,pc⟩ := select_run e targets (ev.found e start) (ev.mask held)
  rw [if_pos miss] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets h.toControl pc
  refine ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append tail,abi,?_⟩
  have eq : action (arena a a.initial) (req a) = .ignore := by
    rw [action_for tracked,perform]
    rw [if_pos (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat = 0 from miss)]
  simp only [update,eq]
  unfold arena
  rw [mem]
  exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

end Quic.RefLost.X86_64
