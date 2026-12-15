import Proofs.QuicStreamDropRISCV64Keep

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

structure Received (l : Load .linuxRV) (a : Invocation) (d : Links .linuxRV) (t : RAMMachine)
    (c : StreamDropRx.RISCV64.Invocation) (es : List Event) (v r : RAMMachine) : Prop where
  pre : straight a (receiveTrace (buffers a)) t c.initial
  coords : StreamDropRx.RISCV64.buffers c = receiveBuffers .linuxRV (buffers a)
  link : c.callee = d.release
  physical : c.physical = a.physical
  footprint : c.footprint = a.footprint
  loaded : StreamDropRx.RISCV64.Loaded d.receiver c
  run : StreamDropRx.RISCV64.run d.receiver c es (c,v)
  calls : StreamDropRx.RISCV64.releaseCalls d.receiver c es (c,v)
  steps : StreamDropRx.RISCV64.Steps (receiveBuffers .linuxRV (buffers a)).entry (buffers a).heapEntry es c.initial v
  last : EndState l a v r
  result : Outcome a.input.heap (origin a) a.input.offsets a.input.receive (arena a r)
  trace : ExitTrace (buffers a) (origin a) a.input.heap a.input.offsets a.input.receive true
    (receiveTrace (buffers a) ++ es ++ returnTrace (buffers a))
  scope : ∀ event ∈ es, inScope .linuxRV (buffers a) event
  bound : es.length ≤ 32 + 2424 * a.input.receive.length

theorem receive (e : Loaded l a) (access : Access l a d) {first : List Event} {t : RAMMachine}
    {mid : Bytes} {k : Heap mid a.extent} (h : Phase l a first s t k)
    (done : finished a = true) :
    ∃ c es v r, Received l a d t c es v r := by
  let p := buffers a
  have pc := h.pc
  rw [if_pos done] at pc
  obtain ⟨u,pre,entry,link,ctl,arg0,arg1,offset,keep⟩ :=
    prepare e h.ctl pc h.pointer
  rw [← buffer_entry e] at pre
  let q := childArgs a d u
  have view : ∀ i < a.extent, RX.stateBytes (bytes a u) q i = clear (origin a) mid i := by
    intro i hi
    have st : q.state = p.state := by
      change reg u .x10 = _
      rw [reg,arg0]; rfl
    unfold StreamDropRx.Registered.stateBytes
    rw [st]
    exact (keep i hi).trans (h.view i hi)
  have word : RX.offsetWord (bytes a u) q = origin a := by
    have ptr : q.offset = nestedOffset p := by
      change reg u .x11 = _
      rw [reg,arg1]; rfl
    unfold StreamDropRx.Registered.offsetWord
    rw [ptr]; exact offset
  let input := receiveInput (q := q) (m := bytes a u) rfl h.path a.input.stream
    a.input.pending a.input.exclusive view word
  let c := childCall a d u input
  obtain ⟨coords,loaded⟩ := establishChild e access entry link ctl arg0 arg1 input
  have coord : StreamDropRx.RISCV64.buffers c = receiveBuffers .linuxRV p := coords
  obtain ⟨es,v,child⟩ := StreamDropRx.RISCV64.witness loaded
  obtain ⟨stack,saved,atEnd,outside⟩ :=
    afterReceive e access.dispatch.room ctl coords child
  obtain ⟨r,last⟩ := endState e stack saved atEnd outside
  have childSteps := child.checked.steps
  rw [coord] at childSteps
  obtain ⟨tail,rs,out,_,events,loop⟩ := child.loop
  refine ⟨c,es,v,r,⟨pre,receiveTrace_away e.geometry⟩,coord,rfl,rfl,rfl,loaded,
    StreamDropRx.RISCV64.as_run loaded child,?_,childSteps,last,?_,?_,?_,child.bound⟩
  · intro left right step split prefixRun _ hit
    have checked := child.checked
    rw [split] at checked
    rw [← StreamDropRx.RISCV64.buffer_entry loaded] at prefixRun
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

end Quic.StreamDrop.RISCV64
