import Proofs.QuicFrameAckARM64Truncated
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64ResultSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def positionLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+604,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+608,4,[]⟩,
   ⟨b.entry+612,4,[]⟩]

theorem positionScope (e : Loaded l a) : Scoped os.profile a.b (positionLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 216,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {s : Arm64.State}

theorem returnPosition (e : Loaded l a) (h : AtResult a s 604) {next err : Address}
    (cur : reg s 20 = a.b.packet+next)
    (code : reg s 1 = err) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next err := by
  have g := e.geometry
  have p0 := h.pc
  have pkt : wordAt (bytes s.mem) (cell os.profile a.b 216) = a.b.packet :=
    h.bank.value _ _ (by simp [held])
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have loc : s.sp+216 = cell os.profile a.b 216 := congrArg (fun y : Address => y+216) h.sp
  have value : s.mem.read64 (s.sp+216) = a.b.packet := by
    rw [loc,read_word _ _ (g.frameFit (d := 216) (by cases os <;> decide))]
    exact pkt
  have r0 := at_inst604 (s := s) e h.frame h.live p0 al
    (Framed.read (s := s) e h.frame _ _ (by rw [loc];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide))))))))
  let u1 := inst604 s
  have p1 : u1.pc = a.b.entry+608 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[(.read,s.sp+216,8)]⟩] s u1 at r0
  rw [loc] at r0
  have r1 := at_inst608 (s := u1) e h.frame h.live p1
  let u2 := inst608 u1
  have p2 : u2.pc = a.b.entry+612 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+608,4,[]⟩] u1 u2 at r1
  have r2 := at_inst612 (s := u2) e h.frame h.live p2
  let u3 := inst612 u2
  have p3 : u3.pc = a.b.entry+624 := by
    change u2.pc+12 = _
    rw [p2,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+612,4,[]⟩] u2 u3 at r2
  have ready : AtResult a u3 624 := ⟨h.frame,p3,h.sp,h.live,h.ambient,h.bank⟩
  have low : reg u3 9 = next := by
    change reg s 20 - s.mem.read64 (s.sp+216) = _
    rw [cur,value,BitVec.add_comm,BitVec.add_sub_cancel]
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready low (err := err) code c
  have path : Path engine os.profile a.b (positionLog os a.b) s u3 := r0.append (r1.append (r2))
  rw [List.map_append]
  exact ⟨t,(Route.block path (positionScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.ARM64
