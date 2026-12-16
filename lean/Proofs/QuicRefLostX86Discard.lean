import Proofs.QuicRefLostX86Resolve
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


def discardTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 66,7,[(.read,v,8)]⟩,⟨addr p.entry 73,6,[]⟩]

theorem discard_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Crypto a s)
    (pc : AtSite a s 66) :
    ∃ t, Steps (buffers a).entry (discardTrace (buffers a) (spacePtr a)) s t ∧ Crypto a t ∧
      AtSite a t (if discarded a then 282 else 79) := by
  let p := buffers a
  let u := scalar p.entry s 66
  let t := scalar p.entry u 73
  have step := scalarStep (s := s) 66 (by decide) (h.image e) pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream (by intro bad;contradiction)
    (scalarStep (s := u) 73 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t))
  have flag : (!u.flags.zf) = discarded a := by
    change (! (Quic.HeapFree.X86_64.logic s .q (s.mem.readSize .q s.regs.rax &&& 4)).flags.zf) = _
    rw [Quic.HeapFree.X86_64.flag_zero,h.ptr,h.flags e,masked_discard]
    unfold discarded
    cases (flagsWord a).getLsbD 2 <;> decide
  refine ⟨t,by simpa only [discardTrace,observe,h.ptr] using step,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,?_⟩
  change addr p.entry (if !u.flags.zf then 282 else 79) = _
  rw [flag]

end Quic.RefLost.X86_64
