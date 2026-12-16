import Proofs.QuicRefLostX86Live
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

theorem streamField (a : Invocation os) (ok : answer a ≠ 0) :
    Field (buffers a) (livePtr a + 48) ((answer a).toNat+48) := by
  have fit : (answer a).toNat + 352 ≤ (buffers a).extent := (a.input.live ok).1
  have align : (answer a).toNat % 8 = 0 := (a.input.live ok).2.2
  refine ⟨?_,by omega,by omega⟩
  exact field_pos _ _ 48

theorem hit_run (e : Loaded l a) (z : FindEnv a d) (targets : Targets (buffers a))
    {mask : Address} (tracked : route (tag a) = .lookup mask) (ok : answer a ≠ 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ liveTrace p) u t ∧ Live a t ∧
      t.regs.r13 = mask ∧ AtSite a t (if mask = 0 then 224 else 271) := by
  obtain ⟨s,path,start,held⟩ := prefix_run e targets tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,bits,pc⟩ := select_run e targets (ev.found e start) (ev.mask held)
  rw [if_neg ok] at pc
  obtain ⟨t,work,live,flags,next⟩ := live_run e targets h bits pc
  exact ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append work,live,flags,next⟩

theorem flag_run (e : Loaded l a) (z : FindEnv a d) (targets : Targets (buffers a))
    {mask : Address} (tracked : route (tag a) = .lookup mask) (ok : answer a ≠ 0) (nz : mask ≠ 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ liveTrace p ++ streamFlagTrace p (livePtr a + 48) ++ flagExit p) u t ∧
      Returned a t ∧ View p (arena a t) (update (arena a a.initial) (req a)) := by
  obtain ⟨s,u,v,path,start,run,len,safe,branch,h,bits,pc⟩ := hit_run e z targets tracked ok
  rw [if_neg nz] at pc
  obtain ⟨w,step,c,here,eff⟩ := streamFlag e targets h.toControl (h.view e) (streamField a ok) pc h.ptr bits
  obtain ⟨t,tail,abi,mem⟩ := exit_flag e targets c here
  refine ⟨s,u,t,path,start,run,len,safe,(branch.append step).append tail,abi,?_⟩
  have eq : action (arena a a.initial) (req a) = setFlag (arena a a.initial) ((answer a).toNat+48) mask := by
    rw [action_for tracked,perform]
    rw [if_neg (show RefAcked.lookup (arena a a.initial) (req a).ref.toNat ≠ 0 from ok),if_neg nz]
    rfl
  simp only [update,eq,setFlag]
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.X86_64
