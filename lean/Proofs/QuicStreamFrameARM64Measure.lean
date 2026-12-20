import Proofs.QuicStreamFrameRoom
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RoomSites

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
variable {ring : Load os.profile}

open Arm64
theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

def measureLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+180,4,[(.read,localPtr p b 8,8)]⟩,
   ⟨b.entry+184,4,[(.read,localPtr p b 24,8)]⟩,
   ⟨b.entry+188,4,[]⟩,
   ⟨b.entry+192,4,[]⟩]

theorem measureScope (e : Loaded l a) : Scoped os.profile a.b (measureLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 8,8)) (show reads os.profile a.b (localPtr os.profile a.b 8) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 8) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 24,8)) (show reads os.profile a.b (localPtr os.profile a.b 24) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 24) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem measure (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 180)
    (id : Encoded os.profile a.b fit .streamID (bytes s.mem))
    (offset : Encoded os.profile a.b fit .streamOffset (bytes s.mem)) :
    ∃ t, Path engine os.profile a.b (measureLog os.profile a.b) s t ∧
      Active a t 196 ∧ reg t 24 = (headerWord a.b.q fit) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have ptr8 : s.sp+8 = localPtr os.profile a.b 8 := by
    rw [h.sp];exact localCell 8
  have word8 : s.mem.read64 (s.sp+8) = widthWord a.b.q fit .streamID := by
    rw [ptr8]
    erw [Quic.TPWrite.ARM64.read_word _ _ (Field.streamID.widthValid g)]
    exact id.size
  have access8 : s.mem.canRead (s.sp+8) 8 = true := h.frame.read e _ _ (by
    rw [ptr8];exact .inr (.inr (.inr (.inr (g.localInside (off := 8) (by decide) (by decide))))))
  have ptr24 : s.sp+24 = localPtr os.profile a.b 24 := by
    rw [h.sp];exact localCell 24
  have word24 : s.mem.read64 (s.sp+24) = widthWord a.b.q fit .streamOffset := by
    rw [ptr24]
    erw [Quic.TPWrite.ARM64.read_word _ _ (Field.streamOffset.widthValid g)]
    exact offset.size
  have access24 : s.mem.canRead (s.sp+24) 8 = true := h.frame.read e _ _ (by
    rw [ptr24];exact .inr (.inr (.inr (.inr (g.localInside (off := 24) (by decide) (by decide))))))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst180 s
  have r0 := at_inst180 (s := s) e h.frame h.live h.pc al access8
  have p1 : u.pc = a.b.entry+184 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let v := inst184 u
  have r1 := at_inst184 (s := u) e h.frame h.live p1 al access24
  have p2 : v.pc = a.b.entry+188 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let w := inst188 v
  have r2 := at_inst188 (s := v) e h.frame h.live p2
  have p3 : w.pc = a.b.entry+192 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let t := inst192 w
  have r3 := at_inst192 (s := w) e h.frame h.live p3
  have p4 : t.pc = a.b.entry+196 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (measureLog os.profile a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+180,4,[(.read,s.sp+8,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+184,4,[(.read,s.sp+24,8)]⟩] u v at r1
    rw [ptr8] at r0
    rw [ptr24] at r1
    exact r0.append (r1.append (r2.append r3))
  refine ⟨t,path,⟨h.frame,p4,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.vectors,h.platform⟩,?_,rfl⟩
  change s.mem.read64 (s.sp+8) + s.mem.read64 (s.sp+24) + 3 = _
  rw [word8,word24,headerSum]

end Quic.StreamFrame.ARM64
