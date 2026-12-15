import Proofs.QuicStreamDropX86Keep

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

structure Received {os : OS} (l : Load os.profile) (a : Invocation os) (d : Links os.profile) (t : Cpu)
    (c : StreamDropRx.X86_64.Invocation os) (es : List Event) (v r : Cpu) : Prop where
  pre : straight a (receiveTrace (buffers a)) t c.initial
  coords : StreamDropRx.X86_64.buffers c = receiveBuffers os.profile (buffers a)
  link : c.callee = d.release
  readable : c.readable = a.readable
  writable : c.writable = a.writable
  executable : c.executable = a.executable
  loaded : StreamDropRx.X86_64.Loaded d.receiver c
  run : StreamDropRx.X86_64.run d.receiver c es v
  calls : StreamDropRx.X86_64.releaseCalls d.receiver c es v
  steps : StreamDropRx.X86_64.Steps (receiveBuffers os.profile (buffers a)).entry (buffers a).heapEntry es c.initial v
  last : EndState l a v r
  result : Outcome a.input.heap (origin a) a.input.offsets a.input.receive (arena a r)
  trace : ExitTrace os (buffers a) (origin a) a.input.heap a.input.offsets a.input.receive true
    (receiveTrace (buffers a) ++ es ++ returnTrace (buffers a))
  scope : ∀ event ∈ es, inScope os.profile (buffers a) event
  bound : es.length ≤ 32 + 2424 * a.input.receive.length

theorem receive (e : Loaded l a) (access : Access l a d) {first : List Event} {t : Cpu}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = true) :
    ∃ c es v r, Received l a d t c es v r := by
  let p := buffers a
  have pc := h.pc
  rw [if_pos done] at pc
  obtain ⟨u,pre,entry,sp,live,regs,env,memory,saved,arg0,arg1,link,offset,keep⟩ :=
    prepare e h.ctl pc h.pointer
  let q := childArgs a d u
  have view : ∀ i < a.extent, RX.stateBytes (bytes u.mem) q i = clear (origin a) mid i := by
    intro i hi
    have st : q.state = p.state := arg0
    unfold StreamDropRx.Registered.stateBytes
    rw [st]
    exact (keep i hi).trans (h.view i hi)
  have word : RX.offsetWord (bytes u.mem) q = origin a := by
    have fit : u.regs.rsi.toNat + 8 ≤ 2^64 := by
      rw [arg1]
      exact Nat.le_trans (stack_inside e.geometry (off := 24) (width := 8) (by decide) (by decide)).2
        e.geometry.stackValid
    exact (Quic.HeapFree.X86_64.le64 _ _ fit).trans offset
  let input := receiveInput (q := q) (m := bytes u.mem) rfl h.path a.input.stream
    a.input.pending a.input.exclusive view word
  let c := childCall a d u input
  obtain ⟨coords,loaded⟩ := establishChild e access entry sp live env memory arg0 arg1 link input
  have coord : StreamDropRx.X86_64.buffers c = receiveBuffers os.profile p := coords
  obtain ⟨es,v,child⟩ := StreamDropRx.X86_64.witness loaded
  obtain ⟨restored,atEnd,outside⟩ :=
    afterReceive e access.dispatch.room sp regs env memory saved coords child
  obtain ⟨r,last⟩ := endState e restored atEnd outside
  have childSteps := child.checked.steps
  rw [coord] at childSteps
  obtain ⟨tail,rs,out,events,loop⟩ := child.loop
  refine ⟨c,es,v,r,⟨pre,receiveTrace_away e.geometry⟩,coord,rfl,rfl,rfl,rfl,loaded,
    StreamDropRx.X86_64.as_run loaded child,?_,childSteps,last,?_,?_,?_,child.bound⟩
  · intro left right step split prefixRun _ hit
    have checked := child.checked
    rw [split] at checked
    rw [← StreamDropRx.X86_64.buffer_entry loaded] at prefixRun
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

end Quic.StreamDrop.X86_64
