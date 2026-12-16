import Proofs.QuicRefAckedReset
import Proofs.QuicRefAckedX86Live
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


theorem flags_slot (e : Loaded l a) (live : answer a ≠ 0) :
    FlagSlot (buffers a) (answer a) := by
  obtain ⟨fit,_,aligned⟩ := a.input.live live
  exact e.geometry.flags fit aligned

structure MarkReady (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s (callOffset .reset)
  flags : s.regs.rdi = flagsPtr (buffers a) (answer a)
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def markSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 103,3,[]⟩,⟨addr p.entry 106,4,[]⟩]

theorem mark_ready (e : Loaded l a) (targets : Targets (buffers a)) (h : Selected a s)
    (pc : AtSite a s 103) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a)) s t ∧ MarkReady a t := by
  let p := buffers a
  let u := scalar p.entry s 103
  let t := scalar p.entry u 106
  have path := scalarStep (s := s) 103 (by decide) (h.image e) pc h.running (canonical_code e)
    targets.lookup targets.stream targets.reset (by intro bad;contradiction)
    (scalarStep (s := u) 106 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.lookup targets.stream targets.reset (by intro bad;contradiction) (.stop t))
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,?_,h.stack⟩
  change s.regs.rax + s.regs.rbx + 48 = _
  rw [h.result,h.base,BitVec.add_comm (answer a)];rfl

structure MarkStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .reset s where
  flags : s.regs.rdi = flagsPtr (buffers a) (answer a)
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem mark_start (e : Loaded l a) (targets : Targets (buffers a)) (h : Selected a s)
    (pc : AtSite a s 103) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a) ++ [callEvent (buffers a) .reset]) s t ∧
      MarkStart a t := by
  obtain ⟨u,path,ready⟩ := mark_ready e targets h pc
  obtain ⟨run,entered,_⟩ := launch_site e targets ready.toControl _ ready.pc
  exact ⟨_,path.append run,entered,
    ready.flags,
    ready.stack.trans (pushed_frame e.geometry _ _)⟩

end Quic.RefAcked.X86_64
