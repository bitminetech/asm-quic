import Proofs.QuicRefLostX86Crypto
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


def resolveTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 59,4,[(.read,frame p,8)]⟩,⟨addr p.entry 63,3,[]⟩]

theorem resolve_run (e : Loaded l a) (targets : Targets (buffers a)) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (resolveTrace (buffers a)) s t ∧ Crypto a t ∧ AtSite a t 66 := by
  let p := buffers a
  let u := scalar p.entry s 59
  let t := scalar p.entry u 63
  have step := scalarStep (s := s) 59 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream (by intro bad;contradiction)
    (scalarStep (s := u) 63 (by decide) (h.image e) rfl h.running (canonical_code e)
      targets.space targets.lookup targets.stream (by intro bad;contradiction) (.stop t))
  have value : u.regs.rax = spaceWord a := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [h.sp]
    have rd := h.result
    unfold getLocal localWord slot at rd
    rw [BitVec.add_zero] at rd
    exact rd
  refine ⟨t,by simpa only [resolveTrace,observe,h.sp] using step,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.refPtr,h.stack,?_⟩,rfl⟩
  change u.regs.rax + s.regs.r12 = _
  rw [value,h.connPtr,BitVec.add_comm];rfl

end Quic.RefLost.X86_64
