import Proofs.QuicRefAckedIdle
import Proofs.QuicRefAckedX86Visible
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : Cpu}


theorem joined {xs ys : List Event}
    (left : ∀ ev ∈ xs, allowed os.profile p ev)
    (right : ∀ ev ∈ ys, allowed os.profile p ev) :
    ∀ ev ∈ xs ++ ys, allowed os.profile p ev :=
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
  have ret := returnSafe e.geometry
  have bounds := brief (buffers a) (frameRef a) (tag a)
  by_cases tracked : tag a = 2 ∨ tag a = 7
  · by_cases miss : answer a = 0
    · obtain ⟨s,u,t,xs,site,call,len,_,ys,abi,view,_⟩ :=
        miss_run e h.find h.targets tracked miss
      refine ⟨_,t,.stale ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩
          ⟨ys,joined (selectSafe e.geometry) ret⟩,abi,
        Outcome.idle a.input view (fun _ => miss),⟨?_⟩,?_⟩
      · simp only [expose,if_pos tracked,if_pos miss,Visible,lookupTrace,markTrace]
      · rw [History.count,List.length_append];omega
    by_cases reset : tag a = 7
    · obtain ⟨s,u,w,y,t,xs,site,call,len,_,ys,mark,run,short,_,tail,abi,view,_⟩ :=
        reset_run e h.find h.reset h.targets reset miss
      refine ⟨_,t,.reset ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩ ⟨ys,resetSafe e⟩
        (mark.location e) run ⟨tail,ret⟩,abi,Outcome.reset a.input view reset miss,⟨?_⟩,?_⟩
      · simp only [expose,if_pos tracked,if_neg miss,if_pos reset,Visible,lookupTrace,markTrace]
      · rw [History.count];omega
    have kind := tracked.resolve_right reset
    obtain ⟨s,u,w,y,t,log,xs,site,call,len,_,ys,child,run,short,visible,tail,abi,result⟩ :=
      stream_run e h.find h.stream h.targets kind miss
    refine ⟨_,t,.stream ⟨xs,prefixSafe e⟩ ⟨site.location e,call⟩ ⟨ys,streamSafe e⟩
      (child.location e) run ⟨tail,joined (backSafe e.geometry) ret⟩,abi,result,⟨?_⟩,?_⟩
    · simp only [expose,if_pos tracked,if_neg miss,if_neg reset,Visible,lookupTrace]
      rw [stream_layout e] at visible
      exact ⟨log,visible,rfl⟩
    · rw [History.count,List.length_append];omega
  · obtain ⟨t,xs,abi,view,_⟩ := ignore_run e h.targets tracked
    refine ⟨_,t,.ignored ⟨xs,joined (openSafe e) ret⟩,abi,
      Outcome.idle a.input view (fun yes => False.elim (tracked yes)),⟨?_⟩,?_⟩
    · simp only [expose,if_neg tracked,Visible,lookupTrace,markTrace]
    · rw [History.count,List.length_append];omega

theorem arbitrary (h : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total h
  cases done.path.unique h.loaded done.abi run
  exact ⟨log,done⟩

end Quic.RefAcked.X86_64
