import Proofs.QuicStreamResetLocalX86Finish
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


set_option maxHeartbeats 550000

theorem total (ready : Ready l a) : ∃ es r, Completed l a es r := by
  let e := ready.loaded
  let p := buffers a
  let f := flags (original a) (origin a)
  let k := publicKey a.input
  have reset : k.reset = f.getLsbD 11 := rfl
  obtain ⟨s,pre,pc,ctl,ptr,wf,view⟩ := decidePath e
  cases bit : (flags (original a) (origin a)).getLsbD 11
  · rw [bit] at pc
    have fresh : already (original a) (origin a) = false := bit
    obtain ⟨u,update,pc',ctl',changedView⟩ := prepare e ctl pc ptr wf view
    obtain ⟨v,call,atD,same⟩ := invoke e ctl' pc'
    have view' : ∀ i < p.extent, current a v i = updated (original a) (origin a) (errorCode a) i :=
      fun i hi => (same i hi).trans (changedView i hi)
    obtain ⟨input,key,tx,rx,result⟩ := childInput e atD fresh view'
    let c := childCall a v input
    obtain ⟨d,access⟩ := ready.access
    have child : StreamDrop.X86_64.Ready a.callee c := establish e access atD input
    obtain ⟨inner,t,cert⟩ := StreamDrop.X86_64.total child
    have coords : StreamDrop.X86_64.buffers c = p.drop os.profile := childCoordinates e atD
    obtain ⟨mem,rest,after⟩ := afterDrop e atD cert
    obtain ⟨r,exit⟩ := finish e mem rest after
    let first := beforeDrop p (origin a) (f.getLsbD 8)
    have prefixRun : Steps p.entry first a.initial v := by
      exact steps_append pre (steps_append update call)
    have body := cert.path.1
    rw [coords] at body
    have post := outerPath exit.steps (d := p.heapEntry) (b := p.dropEntry)
      (c := (p.receiver os.profile).entry) (.stop r)
    rw [List.append_nil] at post
    have whole := outerPath prefixRun (innerPath body post)
    rw [← List.append_assoc] at whole
    refine ⟨first ++ inner ++ returnTrace p,r,⟨whole,exit.pc⟩,
      ⟨e.caller,Or.inr ⟨first,inner,returnTrace p,c,t,rfl,prefixRun,coords,rfl,
        rfl,rfl,rfl,child,cert.path,cert.calls,exit.steps⟩⟩,?_,exit.status,exit.abi,exit.memory,?_,?_,?_⟩
    · rw [exit.arenaEq]; exact result cert
    · intro event hit
      rcases List.mem_append.mp hit with h|h
      · rcases List.mem_append.mp h with h|h
        · exact startScope e _ event h
        · have scope := cert.scope event h
          rw [coords] at scope
          exact Or.inr scope
      · exact endScope e event h
    · change Shape os k _
      unfold Shape
      rw [if_neg (by rw [reset]; exact Bool.eq_false_iff.mp bit)]
      refine ⟨a.callee,c,inner,t,key,child,cert.path,?_⟩
      simp only [k,publicKey,first,p,f,origin,original,initialBytes,buffers]
    · have childBound : inner.length ≤ 96 + 2424 * (input.offsets.length + input.receive.length) := cert.bound
      rw [tx,rx] at childBound
      have localBound : first.length + (returnTrace p).length ≤ 32 := short _ _ _
      rw [List.length_append,List.length_append]
      omega
  · rw [bit] at pc
    obtain ⟨mem,rest,after⟩ := skipDrop e ctl pc
    obtain ⟨r,exit⟩ := finish e mem rest after
    have ran := steps_append pre exit.steps
    have path := outerPath ran (b := p.dropEntry) (c := (p.receiver os.profile).entry)
      (d := p.heapEntry) (.stop r)
    rw [List.append_nil] at path
    refine ⟨_,r,⟨path,exit.pc⟩,⟨e.caller,Or.inl ran⟩,?_,exit.status,exit.abi,exit.memory,?_,?_,?_⟩
    · rw [exit.arenaEq]; exact repeatReset a.input.queues bit view
    · intro ev hit
      rcases List.mem_append.mp hit with h|h
      · exact Or.inl (decision_scope e.geometry _ a.input.codeFit a.input.flagsFit _ h)
      · exact endScope e ev h
    · change Shape os k _
      unfold Shape
      rw [if_pos (reset.trans bit)]
      simp only [k,publicKey,p,origin,initialBytes,buffers]
    · refine Nat.le_trans ?_ (Nat.le_add_right 128 _)
      simp [decisionTrace,recordTrace,prefixTrace,returnTrace]

theorem arbitrary (ready : Ready l a) {es : List Event} {r : Cpu}
    (ran : run l a es r) : Completed l a es r := by
  obtain ⟨xs,t,cert⟩ := total ready
  have ret : (buffers a).ret = continuation l := ready.loaded.returning
  obtain ⟨eq,final⟩ := complete_unique ready.loaded.geometry ran.1 cert.path.1
    (by rw [ret]; exact ran.2) (by rw [ret]; exact cert.path.2)
  rw [eq,final]; exact cert

end Quic.StreamResetLocal.X86_64
