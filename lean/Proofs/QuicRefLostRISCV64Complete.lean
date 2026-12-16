import Proofs.QuicRefLostRISCV64Visible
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
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}


theorem finish_ignore (h : Ready l a z)
    (kind : route (tag a) = .ignore) : ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨t,path,abi,view⟩ := ignore_run e h.scratch kind
  refine ⟨_,t,.ignored ⟨path,joined (openSafe e) (returnTraceSafe e)⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,Visible]
  · have top := opening_bound e
    simp only [History.count,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_retire (h : Ready l a z)
    (kind : route (tag a) = .retire) : ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨t,path,abi,view⟩ := retire_run e h.scratch kind
  refine ⟨_,t,.ignored ⟨path,joined (joined (openSafe e) (retireTraceSafe e)) (retireExitSafe e)⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,Visible]
  · have top := opening_bound e
    simp only [History.count,retireTrace,retireExit,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_advertise (h : Ready l a z) {mask : Address}
    (kind : route (tag a) = .advertise mask) : ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨t,path,abi,view⟩ := advertise_run e h.scratch kind
  refine ⟨_,t,.ignored ⟨path,joined (joined (openSafe e) (connFlagTraceSafe e)) (returnTraceSafe e)⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,Visible]
  · have top := opening_bound e
    simp only [History.count,connFlagTrace,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_crypto (h : Ready l a z) (kind : route (tag a) = .crypto) :
    ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨s,u,t,xs,site,run,len,_,ys,abi,view⟩ := crypto_run e z.space h.scratch kind
  refine ⟨_,t,.crypto ⟨xs,pnPrefixSafe e⟩ (site.location e) run ⟨ys,pnSuffixSafe e⟩,
    abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,Visible,pnPrefix,pnTrace,pnSuffix,afterDiscard,
      afterCompare,visibleSuffix,decide_eq_true_eq]
  · have top := opening_bound e
    have tail := pnSuffix_bound a
    simp only [History.count,pnPrefix,spaceSetup,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_miss (h : Ready l a z) {mask : Address}
    (kind : route (tag a) = .lookup mask) (miss : answer a = 0) :
    ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨s,u,t,xs,site,call,len,_,ys,abi,view⟩ := miss_run e z.find h.scratch kind miss
  refine ⟨_,t,.stale ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩
    ⟨ys,joined (selectTraceSafe e) (returnTraceSafe e)⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,if_pos miss,Visible,lookupTrace]
  · have top := opening_bound e
    simp only [History.count,prefixTrace,selectTrace,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_flag (h : Ready l a z) {mask : Address}
    (kind : route (tag a) = .lookup mask) (ok : answer a ≠ 0) (nz : mask ≠ 0) :
    ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨s,u,t,xs,site,call,len,_,ys,abi,view⟩ := flag_run e z.find h.scratch kind ok nz
  refine ⟨_,t,.stale ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩
    ⟨ys,joined (joined (joined (selectTraceSafe e) (liveTraceSafe e))
      (streamFlagTraceSafe e ok)) (flagExitSafe e)⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,if_neg ok,if_neg nz,Visible,lookupTrace]
  · have top := opening_bound e
    simp only [History.count,prefixTrace,selectTrace,liveTrace,streamFlagTrace,flagExit,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem finish_stream (h : Ready l a z)
    (kind : route (tag a) = .lookup 0) (ok : answer a ≠ 0) :
    ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨s,u,v,log,w,t,xs,site,call,len,_,ys,child,run,short,⟨start,vis⟩,tail,abi,view⟩ :=
    retry_run e z.find z.stream h.scratch kind ok
  refine ⟨_,t,.stream ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩ ⟨ys,retrySafe e⟩
    (child.location e) run ⟨tail,streamExitSafe e⟩,abi,view,⟨?_⟩,?_⟩
  · simp only [expose,kind,disclose,if_neg ok,if_pos rfl,Visible,lookupTrace]
    rw [(start.handoff e z.stream kind ok).key (bound_calls e z.calls)] at vis
    exact ⟨log,vis,rfl⟩
  · have top := opening_bound e
    simp only [History.count,prefixTrace,retryTrace,selectTrace,liveTrace,offsetTrace,
      paramTrace,fillTrace,streamSetup,streamExit,returnTrace,List.length_append,List.length_nil,List.length_cons]
    omega

theorem total (h : Ready l a z) : ∃ log t, Completed a z log t := by
  cases kind : route (tag a) with
  | ignore => exact finish_ignore h kind
  | advertise mask => exact finish_advertise h kind
  | retire => exact finish_retire h kind
  | crypto => exact finish_crypto h kind
  | lookup mask =>
    by_cases miss : answer a = 0
    · exact finish_miss h kind miss
    by_cases zero : mask = 0
    · subst mask
      exact finish_stream h kind miss
    exact finish_flag h kind miss zero

theorem arbitrary (h : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total h
  cases done.path.unique h.loaded done.abi run
  exact ⟨log,done⟩

end Quic.RefLost.RISCV64
