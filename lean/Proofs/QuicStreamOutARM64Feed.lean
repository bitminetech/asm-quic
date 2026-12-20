import Proofs.QuicStreamOutARM64FeedSites
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64AfterPut

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}


def feedPC (j : Field) := callOffset j.call + 4

def feedLog (p : Profile) (b : Buffers) (j : Field) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (feedPC j),4,[(.read,Field.out p b,8)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (feedPC j+4),4,[]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped os.profile a.b (feedLog os.profile a.b j) := by
  have g := e.geometry
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,Field.out os.profile a.b,8)) (show reads os.profile a.b (Field.out os.profile a.b) 8 from
        .inr (.inr (.inr (subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide)))))))) ?_
  refine Scoped.cons (g.observed (d := feedPC j+4)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem beginField (e : Loaded l a) (res : PutResult a m n j s)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (feedLog os.profile a.b j) s t ∧
      Moving a (bytes s.mem) n j t 0 (j.encoded a.b.q).length := by
  have h : Active a s (feedPC j) n := res.active
  have g := e.geometry
  have room : inside (a.b.stack os.profile) (Field.out os.profile a.b) 8 :=
    subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide))
  have valid := subvalid g.stack room
  have len : s.mem.read64 (Field.out os.profile a.b) =
      BitVec.ofNat 64 (j.encoded a.b.q).length :=
    (Quic.TPWrite.ARM64.read_word _ _ valid).trans res.current.size
  have entry : progressPC j (j.encoded a.b.q).length = loopPC j := by
    rw [progressPC,if_neg (Nat.ne_of_gt (j.positive _))]
  have filled := Copying.beginCopy res.current fit
  have ptr : s.sp+16 = Field.out os.profile a.b := by rw [h.sp];cases os <;> rfl
  have src : s.sp+24 = fieldSource os.profile a.b j 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
      show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have rd := h.frame.read e (s.sp+16) 8 (by rw [ptr];exact .inr (.inr (.inr room)))
  let u := inst208 s
  let t := inst212 u
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (feedPC j+4) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have p2 : t.pc = a.b.entry + BitVec.ofNat 64 (loopPC j) := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];cases j <;> rfl
  have path : Path engine os.profile a.b (feedLog os.profile a.b j) s t := by
    rw [feedLog,← ptr]
    cases j
    · exact (at_inst208 e h.frame h.live h.pc al rd).append (at_inst212 (s := u) e h.frame h.live p1)
    · exact (at_inst256 e h.frame h.live h.pc al rd).append (at_inst260 (s := u) e h.frame h.live p1)
    · exact (at_inst304 e h.frame h.live h.pc al rd).append (at_inst308 (s := u) e h.frame h.live p1)
    · exact (at_inst472 e h.frame h.live h.pc al rd).append (at_inst476 (s := u) e h.frame h.live p1)
    · exact (at_inst520 e h.frame h.live h.pc al rd).append (at_inst524 (s := u) e h.frame h.live p1)
    · exact (at_inst696 e h.frame h.live h.pc al rd).append (at_inst700 (s := u) e h.frame h.live p1)
    · exact (at_inst744 e h.frame h.live h.pc al rd).append (at_inst748 (s := u) e h.frame h.live p1)
  refine ⟨t,path,?_,filled,Nat.zero_add _,src,?_⟩
  · rw [entry]
    exact ⟨h.frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩
  · rw [← ptr] at len;exact len

end Quic.StreamOut.ARM64
