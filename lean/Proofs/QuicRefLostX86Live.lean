import Proofs.QuicRefLostX86Miss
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

def livePtr (a : Invocation os) := (buffers a).state + answer a

structure Live (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  ptr : s.regs.rdi = livePtr a

theorem Live.view (h : Live a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

def liveTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 215,4,[]⟩,⟨addr p.entry 219,3,[]⟩,⟨addr p.entry 222,2,[]⟩]

theorem live_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Selected a s)
    {mask : Address} (held : s.regs.r13 = mask) (pc : AtSite a s 215) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a)) s t ∧ Live a t ∧
      t.regs.r13 = mask ∧ AtSite a t (if mask = 0 then 224 else 271) := by
  let p := buffers a
  let u := scalar p.entry s 215
  let v := scalar p.entry u 219
  let t := scalar p.entry v 222
  have image := h.image e
  have code := canonical_code e
  have run := scalarStep (s := s) 215 (by decide) image pc h.running code
    targets.space targets.lookup targets.stream (by intro bad;contradiction)
    (scalarStep (s := u) 219 (by decide) image rfl h.running code
      targets.space targets.lookup targets.stream (by intro bad;contradiction)
      (scalarStep (s := v) 222 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t)))
  have ptr : u.regs.rdi = livePtr a := by
    change s.regs.rbx + s.regs.rax = _
    rw [h.base,h.result];rfl
  have flag : v.flags.zf = decide (mask = 0) := by
    change (Quic.HeapFree.X86_64.logic u .q u.regs.r13).flags.zf = _
    rw [Quic.HeapFree.X86_64.flag_zero,show u.regs.r13 = mask from held]
  refine ⟨t,run,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,ptr⟩,held,?_⟩
  change addr p.entry (if !v.flags.zf then 271 else 224) = _
  by_cases eq : mask = 0 <;> simp [flag,eq,p]

end Quic.RefLost.X86_64
