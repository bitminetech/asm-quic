import Proofs.QuicRefAckedIdle
import Proofs.QuicRefAckedRISCV64Visible
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}


theorem joined {xs ys : List Event}
    (left : ∀ ev ∈ xs, allowed .linuxRV p ev)
    (right : ∀ ev ∈ ys, allowed .linuxRV p ev) :
    ∀ ev ∈ xs ++ ys, allowed .linuxRV p ev :=
  fun ev hit => (List.mem_append.mp hit).elim (left ev) (right ev)

theorem brief (p : Buffers) (ref : Address) (k : UInt8) :
    (openTrace p ref k).length ≤ 30 ∧ (prefixTrace p ref k).length ≤ 32 ∧
    (returnTrace p).length ≤ 16 ∧ (selectTrace p).length ≤ 4 ∧
    (resetTrace p ref).length ≤ 10 ∧ (streamTrace p ref).length ≤ 24 ∧
    (backTrace p).length ≤ 2 := by
  unfold prefixTrace openTrace routeTrace
  split <;> simp only [firstTrace,locateTrace,returnTrace,selectTrace,resetTrace,streamTrace,
    liveTrace,markSetup,offsetTrace,paramTrace,fillTrace,streamSetup,backTrace,
    List.length_append,List.length_cons,List.length_nil] <;> decide

set_option maxHeartbeats 550000 in
theorem total (h : Ready l a z) : ∃ log t, Completed a z log t := by
  have e := h.loaded
  have ret := returnSafe e.geometry (by rw [buffer_entry e];exact e.codeAligned)
  have bounds := brief (buffers a) (frameRef a) (tag a)
  by_cases tracked : tag a = 2 ∨ tag a = 7
  · by_cases miss : answer a = 0
    · obtain ⟨s,u,t,xs,site,call,len,_,ys,abi,view,_⟩ :=
        miss_run e z.find h.scratch tracked miss
      refine ⟨_,t,.stale ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩
          ⟨ys,joined (selectSafe e.geometry) ret⟩,abi,
        Outcome.idle a.input view (fun _ => miss),⟨?_⟩,?_⟩
      · simp only [expose,if_pos tracked,if_pos miss,Visible,lookupTrace,markTrace]
      · rw [History.count,List.length_append];omega
    by_cases reset : tag a = 7
    · obtain ⟨s,u,w,y,t,xs,site,call,len,_,ys,mark,run,short,_,tail,abi,view,_⟩ :=
        reset_run e z.find h.reset h.scratch reset miss
      refine ⟨_,t,.reset ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩ ⟨ys,resetSafe e⟩
        (mark.location e) run ⟨tail,ret⟩,abi,Outcome.reset a.input view reset miss,⟨?_⟩,?_⟩
      · simp only [expose,if_pos tracked,if_neg miss,if_pos reset,Visible,lookupTrace,markTrace]
      · rw [History.count];omega
    have kind := tracked.resolve_right reset
    obtain ⟨s,u,w,y,t,log,xs,site,call,len,_,ys,child,run,short,visible,tail,abi,result⟩ :=
      stream_run e z.find h.stream h.scratch kind miss
    refine ⟨_,t,.stream ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩ ⟨ys,streamSafe e⟩
      (child.location e) run ⟨tail,joined (backSafe e.geometry) ret⟩,abi,result,⟨?_⟩,?_⟩
    · simp only [expose,if_pos tracked,if_neg miss,if_neg reset,Visible,lookupTrace]
      rw [stream_layout e] at visible
      exact ⟨log,visible,rfl⟩
    · rw [History.count,List.length_append];omega
  · obtain ⟨t,xs,abi,view,_⟩ := ignore_run e h.scratch tracked
    refine ⟨_,t,.ignored ⟨xs,joined (openSafe e) ret⟩,abi,
      Outcome.idle a.input view (fun yes => False.elim (tracked yes)),⟨?_⟩,?_⟩
    · simp only [expose,if_neg tracked,Visible,lookupTrace,markTrace]
    · rw [History.count,List.length_append];omega

theorem arbitrary (h : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total h
  cases done.path.unique h.loaded done.abi run
  exact ⟨log,done⟩

end Quic.RefAcked.RISCV64
