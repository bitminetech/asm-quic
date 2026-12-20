import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Active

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


def checkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+100,4,[(.read,localPtr p b 120,8)]⟩,
   ⟨b.entry+104,4,[]⟩]

theorem checkScope (e : Loaded l a) : Scoped os.profile a.b (checkLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 120,8)) (show reads os.profile a.b (localPtr os.profile a.b 120) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 120) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkGate (e : Loaded l a) (h : AfterGate a s) :
    ∃ t, Path engine os.profile a.b (checkLog os.profile a.b) s t ∧
      Active a t (if admitted a.b.q then 108 else 468) := by
  have g := e.geometry
  have hit := g.localInside (off := 120) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 120).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+120 = localPtr os.profile a.b 120 := by
    rw [h.sp];exact localCell 120
  have data : s.mem.read64 (s.sp+120) = decision a.b := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact h.result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst100 s
  have r0 := at_inst100 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr (.inr hit)))))
  have p1 : u.pc = a.b.entry+104 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst104 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[(.read,s.sp+120,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkLog os.profile a.b) s (inst104 u) :=
    r0.append r1
  have value : reg u 0 = decision a.b := data
  rw [inst104,value,decision_eq] at path
  cases allow : admitted a.b.q
  · have target : u.pc+364 = a.b.entry+468 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩
  · have target : u.pc+4 = a.b.entry+108 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩

end Quic.StreamFrame.ARM64
