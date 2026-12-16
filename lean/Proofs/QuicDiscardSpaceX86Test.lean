import Proofs.QuicDiscardSpaceX86Point
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



def testTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 48,8,[(.read,v,8)]⟩,⟨addr p.entry 56,6,[]⟩]

theorem test_run (e : Loaded l a) (h : Pointed a s 48) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (pn a)) s t ∧
      Pointed a t (if repeated a then 243 else 62) := by
  let p := buffers a
  have rd := prior_word h.view e (flag_field a)

  let u := scalar p.entry s 48
  let t := scalar p.entry u 56
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 48 (by decide) image h.pc h.running code
      (fun bad => False.elim ((by decide : 48 ≠ 257) bad)) (scalarStep (s := u) 56 (by decide) image rfl h.running code
      (fun bad => False.elim ((by decide : 56 ≠ 257) bad)) (.stop t))
  have bit : (!u.flags.zf) = repeated a := by
    rw [← flag_mask]
    change (!(Flags.logic .q (s.mem.readSize .q s.regs.r12 &&& 4) s.undefBit.1 s.flags).zf) = _
    rw [h.ptr,rd]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc,flags]
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,
    h.base,h.request,h.connPtr,h.view,h.ptr,h.success⟩
  · simpa only [testTrace,observe,h.ptr] using path
  · change addr p.entry (if !u.flags.zf then 243 else 62) = _
    rw [bit]

end Quic.DiscardSpace.Machine.X86_64
