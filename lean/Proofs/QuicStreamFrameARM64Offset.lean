import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64GuardSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

def offsetLog (b : Buffers) : List Event :=
  [⟨b.entry+108,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+112,4,[]⟩,
   ⟨b.entry+116,4,[]⟩]

theorem offsetScope (e : Loaded l a) : Scoped os.profile a.b (offsetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetGuard (e : Loaded l a) (h : Active a s 108) :
    ∃ t, Path engine os.profile a.b (offsetLog a.b) s t ∧
      Active a t (if representable a.b.q then 120 else 488) := by
  have g := e.geometry
  have same {v : Address} (hit : inside a.b.args v 8) := h.bank.requestWord g
    (prior := a.initial.mem.read64)
    (after := s.mem.read64)
    (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid)
    (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid) hit
  let u := inst108 s
  let v := inst112 u
  have r0 := at_inst108 e h.frame h.live h.pc (h.frame.read e _ _ (by
    rw [h.request];exact .inr (.inr (.inl g.firstArg))))
  have p1 : u.pc = a.b.entry+112 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst112 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+116 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst116 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (offsetLog a.b) s (inst116 v) := by
    change Path engine os.profile a.b [⟨a.b.entry+108,4,[(.read,reg s 22,8)]⟩] s u at r0
    rw [h.request] at r0
    exact r0.append (r1.append r2)
  let z := s.mem.read64 (reg s 22) >>> 48
  have zero : z = 0 ↔ representable a.b.q := by
    unfold z
    rw [h.request,same g.firstArg,e.fields.offset]
    exact highZero _
  have value : reg v 9 = z := rfl
  rw [inst116,value] at path
  simp only [ne_eq,zero] at path
  by_cases cond : representable a.b.q
  · have target : v.pc+4 = a.b.entry+120 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [cond,not_true_eq_false,if_true,if_false,target] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩
  · have target : v.pc+372 = a.b.entry+488 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [cond,not_false_eq_true,if_true,if_false,target] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩

end Quic.StreamFrame.ARM64
