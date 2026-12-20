import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Offset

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

def emptyLog (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[(.read,b.request+8,16)]⟩,
   ⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,4,[]⟩]

theorem emptyScope (e : Loaded l a) : Scoped os.profile a.b (emptyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,16)) (show reads os.profile a.b (a.b.request+8) 16 from
        .inr (.inr (.inl (inside_offset g.args (d := 8) (by change 8+16 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem emptyGuard (e : Loaded l a) (h : Active a s 120) :
    ∃ t, Path engine os.profile a.b (emptyLog a.b) s t ∧
      Active a t (if empty a.b.q then 468 else 132) := by
  have g := e.geometry
  have hit8 : inside a.b.args (a.b.request+8) 8 := g.requestRead (d := 8) (by decide)
  have hit16 : inside a.b.args (a.b.request+16) 8 := g.requestRead (d := 16) (by decide)
  have same {v : Address} (hit : inside a.b.args v 8) := h.bank.requestWord g
    (prior := a.initial.mem.read64)
    (after := s.mem.read64)
    (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid)
    (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid) hit
  let u := inst120 s
  let v := inst124 u
  have r0 := at_inst120 e h.frame h.live h.pc (h.frame.read e _ _ (by
    rw [h.request];exact .inr (.inr (.inl hit8)))) (h.frame.read e _ _ (by
    rw [h.request,BitVec.add_assoc];exact .inr (.inr (.inl hit16))))
  have p1 : u.pc = a.b.entry+124 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst124 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+128 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst128 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (emptyLog a.b) s (inst128 v) := by
    change Path engine os.profile a.b [⟨a.b.entry+120,4,[(.read,reg s 22+8,16)]⟩] s u at r0
    rw [h.request] at r0
    exact r0.append (r1.append r2)
  let z := s.mem.read64 (reg s 22+8) ||| s.mem.read64 (reg s 22+16)
  have zero : z = 0 ↔ empty a.b.q := by
    unfold z
    rw [h.request,same hit8,same hit16]
    exact bothZero _ _ _ e.fields.fin e.fields.count
  have value : reg v 9 = z := by
    change s.mem.read64 (reg s 22+8) ||| s.mem.read64 (reg s 22+8+8) = z
    rw [BitVec.add_assoc];rfl
  rw [inst128,value] at path
  simp only [ne_eq,zero] at path
  by_cases cond : empty a.b.q
  · have target : v.pc+340 = a.b.entry+468 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [cond,not_true_eq_false,if_true,if_false,target] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩
  · have target : v.pc+4 = a.b.entry+132 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [cond,not_false_eq_true,if_true,if_false,target] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩

end Quic.StreamFrame.ARM64
