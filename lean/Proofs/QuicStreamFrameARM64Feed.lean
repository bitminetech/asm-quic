import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64FeedSites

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

def feedPC : Field → Nat
  | .streamID => 336
  | .streamOffset => 360

def feedLog (p : Profile) (b : Buffers) (j : Field) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (feedPC j),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (feedPC j+4),4,[(.read,j.out p b,8)]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped os.profile a.b (feedLog os.profile a.b j) := by
  have g := e.geometry
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+4)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,j.out os.profile a.b,8)) (show reads os.profile a.b (j.out os.profile a.b) 8 from
        .inr (.inr (.inr (.inr (subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))))))))) ?_
  exact .empty

variable {fit : representable a.b.q} {j : Field}

theorem beginField (e : Loaded l a) (w : Writing a fit s (feedPC j) (beforeField a.b.q fit j)) :
    ∃ t, Path engine os.profile a.b (feedLog os.profile a.b j) s t ∧
      Moving a fit j t 0 (j.encoded a.b.q fit).length := by
  have h := w.exitAt
  have g := e.geometry
  have data := w.filled.field g j
  have room : inside (a.b.stack os.profile) (j.out os.profile a.b) 8 :=
    subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))
  have len : s.mem.read64 (j.out os.profile a.b) =
      BitVec.ofNat 64 (j.encoded a.b.q fit).length :=
    (Quic.TPWrite.ARM64.read_word _ _ (j.widthValid g)).trans data.size
  have entry : progressPC j (j.encoded a.b.q fit).length = loopPC j := by
    rw [progressPC,if_neg (Nat.ne_of_gt (j.positive _ fit))]
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  cases j
  · have ptr : s.sp+8 = Field.streamID.out os.profile a.b := by rw [h.sp];exact localCell 8
    have src : s.sp+16 = fieldSource os.profile a.b .streamID 0 := by
      rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
        show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
    let u := inst336 s
    let t := inst340 u
    have p0 : s.pc = a.b.entry+336 := h.pc
    have p1 : u.pc = a.b.entry+340 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : t.pc = a.b.entry+344 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst336 e h.frame h.live p0
    have r1 := at_inst340 (s := u) e h.frame h.live p1 al (h.frame.read e _ _ (by
      change reads os.profile a.b (s.sp+8) 8;rw [ptr];exact .inr (.inr (.inr (.inr room)))))
    have path : Path engine os.profile a.b (feedLog os.profile a.b .streamID) s t := by
      rw [feedLog,← ptr]
      exact r0.append r1
    refine ⟨t,path,?_,Nat.zero_add _,src,?_⟩
    · rw [entry,partialStart]
      exact ⟨⟨h.frame,h.live,p2,h.sp,h.ambient,h.bank⟩,w.filled,w.dest,w.stream,w.request,
        w.packet,w.report,w.count,w.total,w.selectedFin⟩
    · rw [← ptr] at len;exact len
  · have ptr : s.sp+24 = Field.streamOffset.out os.profile a.b := by rw [h.sp];exact localCell 24
    have src : s.sp+32 = fieldSource os.profile a.b .streamOffset 0 := by
      rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
        show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
    let u := inst360 s
    let t := inst364 u
    have p0 : s.pc = a.b.entry+360 := h.pc
    have p1 : u.pc = a.b.entry+364 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : t.pc = a.b.entry+368 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst360 e h.frame h.live p0
    have r1 := at_inst364 (s := u) e h.frame h.live p1 al (h.frame.read e _ _ (by
      change reads os.profile a.b (s.sp+24) 8;rw [ptr];exact .inr (.inr (.inr (.inr room)))))
    have path : Path engine os.profile a.b (feedLog os.profile a.b .streamOffset) s t := by
      rw [feedLog,← ptr]
      exact r0.append r1
    refine ⟨t,path,?_,Nat.zero_add _,src,?_⟩
    · rw [entry,partialStart]
      exact ⟨⟨h.frame,h.live,p2,h.sp,h.ambient,h.bank⟩,w.filled,w.dest,w.stream,w.request,
        w.packet,w.report,w.count,w.total,w.selectedFin⟩
    · rw [← ptr] at len;exact len

end Quic.StreamFrame.ARM64
