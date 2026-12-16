import Proofs.QuicRefAckedX86Fill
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure StreamReady (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s (callOffset .stream)
  state : s.regs.rdi = (buffers a).state
  request : s.regs.rsi = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def streamSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 90,3,[]⟩,⟨addr p.entry 93,3,[]⟩]

theorem stream_ready (e : Loaded l a) (targets : Targets (buffers a)) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a)) s t ∧ StreamReady a t := by
  let p := buffers a
  let u := scalar p.entry s 90
  let t := scalar p.entry u 93
  have path := scalarStep (s := s) 90 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.lookup targets.stream targets.reset (by intro bad;contradiction)
    (scalarStep (s := u) 93 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.lookup targets.stream targets.reset (by intro bad;contradiction) (.stop t))
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,?_,h.packed,h.stack⟩
  change s.regs.rsp = _
  rw [h.sp,local_arg];unfold localWord slot;simp

structure StreamStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .stream s where
  state : s.regs.rdi = (buffers a).state
  request : s.regs.rsi = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem stream_start (e : Loaded l a) (targets : Targets (buffers a)) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨u,path,ready⟩ := stream_ready e targets h
  obtain ⟨run,entered,_⟩ := launch_site e targets ready.toControl _ ready.pc
  exact ⟨_,path.append run,entered,
    ready.state,ready.request,ready.packed.push _,
    ready.stack.trans (pushed_frame e.geometry _ _)⟩

end Quic.RefAcked.X86_64
