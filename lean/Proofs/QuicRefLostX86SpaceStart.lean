import Proofs.QuicRefLostSpaceLink
import Expected.QuicRefLostX86SpaceRaw
import Proofs.QuicRefLostX86Retry
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def spaceSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 47,4,[]⟩,⟨addr p.entry 51,3,[]⟩]

structure SpaceStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .space s where
  arg : s.regs.rdi = (buffers a).request + 16
  connPtr : s.regs.r12 = connection a
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  out : s.regs.rsi = (buffers a).arg os.profile

theorem space_start (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 47) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  let u := scalar p.entry s 47
  let t := scalar p.entry u 51
  have run := scalarStep (s := s) 47 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream (by intro bad; contradiction)
    (scalarStep (s := u) 51 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t))
  have c : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,_⟩ := launch_site e targets c .space rfl
  refine ⟨_,run.append call,entered,?_,h.connPtr,h.refPtr,h.stack.trans (pushed_frame e.geometry _ _),?_⟩
  · change s.regs.rsi + 16 = _
    rw [h.arg]
  · change s.regs.rsp = _
    rw [h.sp];cases os <;> exact (BitVec.add_zero _).symm

end Quic.RefLost.X86_64
