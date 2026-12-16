import Proofs.QuicHeapFreeX86Words
import Proofs.QuicRefLostX86ReadRetry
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


def earlierTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 91,7,[(.read,v+384,8)]⟩,⟨addr p.entry 98,6,[]⟩]

structure Compared (a : Invocation os) (s : Cpu) : Prop extends Crypto a s where
  pc : AtSite a s (if retryAt a < sentWord a then 104 else 282)
  data : s.regs.rcx = retryAt a

theorem earlier_run (e : Loaded l a) (targets : Targets (buffers a)) (h : RetryReady a s) :
    ∃ t, Steps (buffers a).entry (earlierTrace (buffers a) (spacePtr a)) s t ∧ Compared a t := by
  let p := buffers a
  let u := scalar p.entry s 91
  let t := scalar p.entry u 98
  have path := scalarStep (s := s) 91 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream (by intro bad;contradiction)
    (scalarStep (s := u) 98 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t))
  have flag : u.flags.cf = decide (retryAt a < sentWord a) := by
    change (Quic.HeapFree.X86_64.cmp s .q s.regs.rcx (s.mem.readSize .q (s.regs.rax+384))).flags.cf = _
    rw [Quic.HeapFree.X86_64.comparison_carry,h.ptr,h.sent e,h.startValue]
    rfl
  refine ⟨t,by simpa only [earlierTrace,observe,h.ptr] using path,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,?_,h.startValue⟩
  change addr p.entry (if !u.flags.cf then 282 else 104) = _
  rw [flag]
  by_cases lt : retryAt a < sentWord a <;> simp [AtSite,lt,p]

end Quic.RefLost.X86_64
