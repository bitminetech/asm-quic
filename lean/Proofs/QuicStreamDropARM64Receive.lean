import Proofs.QuicStreamDropARM64Keep

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

structure Received {os : OS} (l : Load os.profile) (a : Invocation os) (d : Links os.profile) (t : State)
    (c : StreamDropRx.ARM64.Invocation os) (es : List Event) (v r : State) : Prop where
  pre : straight a (receiveTrace (buffers a)) t c.initial
  coords : StreamDropRx.ARM64.buffers c = receiveBuffers os.profile (buffers a)
  link : c.callee = d.release
  loaded : StreamDropRx.ARM64.Loaded d.receiver c
  run : StreamDropRx.ARM64.run d.receiver c es v
  calls : StreamDropRx.ARM64.releaseCalls d.receiver c es v
  steps : StreamDropRx.ARM64.Steps (receiveBuffers os.profile (buffers a)).entry (buffers a).heapEntry es c.initial v
  last : EndState l a v r
  result : Outcome a.input.heap (origin a) a.input.offsets a.input.receive (arena a r)
  trace : ExitTrace os (buffers a) (origin a) a.input.heap a.input.offsets a.input.receive true
    (receiveTrace (buffers a) ++ es ++ returnTrace (buffers a))
  scope : ∀ event ∈ es, inScope os.profile (buffers a) event
  bound : es.length ≤ 32 + 2424 * a.input.receive.length

theorem receive (e : Loaded l a) (access : Access l a d) {first : List Event} {t : State}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = true) :
    ∃ c es v r, Received l a d t c es v r := by
  let p := buffers a
  have pc := h.pc
  rw [if_pos done] at pc
  obtain ⟨u,pre,entry,ctl,arg0,arg1,link,offset,keep⟩ :=
    prepare e h.ctl pc h.pointer
  let q := childArgs a d u
  have view : ∀ i < a.extent, RX.stateBytes (bytes u.mem) q i = clear (origin a) mid i := by
    intro i hi
    have st : q.state = p.state := arg0
    unfold StreamDropRx.Registered.stateBytes
    rw [st]
    exact (keep i hi).trans (h.view i hi)
  have word : RX.offsetWord (bytes u.mem) q = origin a := by
    have fit : (reg u 1).toNat + 8 ≤ 2^64 := by
      rw [arg1]
      exact Nat.le_trans (stack_inside e.geometry (off := 32) (width := 8) (by decide) (by decide)).2
        e.geometry.stackValid
    exact (Quic.HeapAlloc.ARM64.le64 _ _ fit).trans offset
  let input := receiveInput (q := q) (m := bytes u.mem) rfl h.path a.input.stream
    a.input.pending a.input.exclusive view word
  let c := childCall a d u input
  obtain ⟨coords,loaded⟩ := establishChild e access entry ctl arg0 arg1 link input
  have coord : StreamDropRx.ARM64.buffers c = receiveBuffers os.profile p := coords
  obtain ⟨es,v,child⟩ := StreamDropRx.ARM64.witness loaded
  obtain ⟨restored,atEnd,outside⟩ :=
    afterReceive e access.dispatch.room ctl coords child
  obtain ⟨r,last⟩ := endState e restored atEnd outside
  have childSteps := child.checked.steps
  rw [coord] at childSteps
  obtain ⟨tail,rs,out,events,loop⟩ := child.loop
  refine ⟨c,es,v,r,⟨pre,receiveTrace_away e.geometry⟩,coord,rfl,loaded,
    StreamDropRx.ARM64.as_run loaded child,?_,childSteps,last,?_,?_,?_,child.bound⟩
  · intro left right step split prefixRun _ hit
    have checked := child.checked
    rw [split] at checked
    rw [← StreamDropRx.ARM64.buffer_entry loaded] at prefixRun
    exact (checked.cut loaded.geometry prefixRun) hit
  · obtain ⟨_,ref⟩ := h.ref
    rw [last.arenaEq]
    have recv : StreamDropRx.ReleaseResult (stream := origin a) input.heap a.input.receive rs out := by
      rw [← word]
      exact loop.reference
    refine bothQueues (heap := input.heap) h.path ref done rfl rfl (fun _ => rfl) view recv ?_
    intro i hi
    have actual := loop.view i hi
    rw [coord] at actual
    exact actual
  · rw [events]
    exact .drop (c := input.heap) h.path coord word rfl rfl (fun _ => Iff.rfl) rfl loop.trace
  · intro event hit
    have scope := child.scope event hit
    rw [coord] at scope
    exact Or.inr scope

end Quic.StreamDrop.ARM64
