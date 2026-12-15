import Proofs.QuicStreamDropX86Receive

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

theorem dropReceive (e : Loaded l a) (access : Access l a d) {first : List Event} {t : Cpu}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = true) : ∃ es r, Completed l a es r := by
  let p := buffers a
  obtain ⟨c,es,v,r,child⟩ := receive e access h done
  let clear := clearTrace p (origin a)
  let pre := receiveTrace p
  let post := returnTrace p
  let last := pre ++ es ++ post
  have left := h.send.checked.steps
  have before := combine h.clear.1 child.pre.1
  obtain ⟨tail,shape,tr⟩ := h.shape
  refine ⟨first ++ clear ++ last,r,⟨?_,child.last.pc⟩,?_,child.result,child.last.status,
    child.last.abi,child.last.memory,?_,⟨tail,last,?_,tr,?_⟩,?_⟩
  · have ret := outerPath (os := os) (p := buffers a) child.last.run.1 (.stop r)
    have rx := innerPath (os := os) (p := buffers a) child.steps ret
    have path := outerPath (os := os) (p := buffers a) (combine left before) rx
    simpa only [last,clear,pre,post,p,List.append_assoc,List.append_nil] using path
  · refine ⟨first,s,left,h.valid,Or.inr ⟨clear ++ pre,es,post,d,c,v,?_,access,
      ⟨before,?_⟩,child.coords,child.link,child.readable,child.writable,child.executable,
      child.loaded,child.run,child.calls,child.last.run⟩⟩
    · simp only [last,List.append_assoc]
    · intro event hit
      exact (List.mem_append.mp hit).elim (h.clear.2 event) (child.pre.2 event)
  · intro event hit
    rcases List.mem_append.mp hit with left | lastHit
    · exact Or.inl ((List.mem_append.mp left).elim (h.send.scope event)
        (clear_scope e.geometry _ (stream_fits a) event))
    · rcases List.mem_append.mp lastHit with start | ending
      · exact (List.mem_append.mp start).elim
          (fun mem => Or.inl (prepare_scope e.geometry event mem)) (child.scope event)
      · exact Or.inl (return_scope e.geometry event ending)
  · rw [shape]
  · rw [done]; exact child.trace
  · have b := h.send.bound
    have br := child.bound
    have cm : clear.length = 4 := rfl
    have pr : pre.length = 5 := rfl
    have lr : post.length = 3 := rfl
    unfold last
    simp only [List.length_append]
    omega

theorem total (entry : Ready l a) : ∃ es r, Completed l a es r := by
  obtain ⟨_,_,_,_,_,phase⟩ := startPhase entry.loaded
  cases bit : finished a with
  | false => exact keepReceive entry.loaded phase bit
  | true =>
    obtain ⟨_,access⟩ := entry.access
    exact dropReceive entry.loaded access phase bit

theorem arbitrary {r : Cpu} {es : List Event}
    (entry : Ready l a) (provided : run l a es r) : Completed l a es r := by
  obtain ⟨other,u,ok⟩ := total entry
  obtain ⟨_,access⟩ := entry.access
  have ret := provided.2
  have back := ok.path.2
  rw [← buffer_return entry.loaded] at ret back
  obtain ⟨rfl,same⟩ := complete_unique entry.loaded.geometry access.dispatch.room
    provided.1 ok.path.1 ret back
  rw [same]
  exact ok

end Quic.StreamDrop.X86_64
