import Proofs.QuicFramesOutARM64CryptoMinSites
import Proofs.QuicFramesOutCryptoMin

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}

def minBaseLog (b : Buffers) : List Event :=
  [⟨b.entry+632,4,[(.read,b.sprec+384,8)]⟩,
   ⟨b.entry+636,4,[(.read,b.sprec+376,8)]⟩,
   ⟨b.entry+640,4,[]⟩,
   ⟨b.entry+644,4,[]⟩,
   ⟨b.entry+648,4,[]⟩]

theorem minBaseScope (e : Loaded l a) : Scoped os.profile a.b (minBaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 632)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads os.profile a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads os.profile a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def minLog (b : Buffers) (_q : Quic.FramesOut.State) := minBaseLog b

theorem minScope (e : Loaded l a) (q : Quic.FramesOut.State) :
    Scoped os.profile a.b (minLog a.b q) := by
  exact minBaseScope e

theorem minLength (b : Buffers) (q : Quic.FramesOut.State) : (minLog b q).length ≤ 7 := by
  exact Nat.le_of_ble_eq_true rfl

def Chosen (b : Buffers) (t : Arm64.State) (q : Quic.FramesOut.State) :=
  reg t 9 = q.sent.toBitVec ∧ reg t 12 = sendWord b q

theorem selectMin (e : Loaded l a) (start : Live a s 632 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (minLog a.b q) s t ∧
      Live a t 652 q ∧ Chosen a.b t q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have fit : a.b.start + q.app.wire.length ≤ 1184 := by
    obtain ⟨_,_,_,dv⟩ := start
    exact dv.room
  have p0 : s.pc = a.b.entry+632 := h.pc
  let u1 := inst632 s
  have r0 := at_inst632 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26+384) 8;rw [h.sprec];exact .inl (g.spaceRead (i := 384) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[(.read,reg s 26+384,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry+636 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst636 u1
  have r1 := at_inst636 (s := u1) e h.frame h.live p1 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26+376) 8;rw [h.sprec];exact .inl (g.spaceRead (i := 376) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+636,4,[(.read,reg s 26+376,8)]⟩] u1 u2 at r1
  rw [h.sprec] at r1
  have p2 : u2.pc = a.b.entry+640 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst640 u2
  have r2 := at_inst640 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+640,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+644 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst644 u3
  have r3 := at_inst644 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+644,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+648 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst648 u4
  have r4 := at_inst648 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+648,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+652 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have sent : reg u5 9 = q.sent.toBitVec := by
    change s.mem.read64 (reg s 26+384) = _
    rw [h.sprec,data.sent]
  have remaining : reg u4 12 = unsent a.b q := by
    change s.mem.read64 (reg s 26+376) - s.mem.read64 (reg s 26+384) = _
    rw [h.sprec,data.size,data.sent]
    rfl
  have room : reg u4 11 = payloadRoom a.b q := budget
  have chosen : reg u5 12 = sendWord a.b q := by
    change (if ConditionHolds .LS (AddWithCarry64 (reg u4 12) (~~~(reg u4 11)) true).2 then
      reg u4 12 else reg u4 11) = _
    rw [Quic.AckFrame.ARM64.cmpLS,remaining,room]
    simp only [decide_eq_true_eq,takeAllIff fit go]
    split
    · exact sendWordAll go (by assumption)
    · exact sendWordPart fit go (by assumption)
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4)))),start.advance rfl ⟨h.frame,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,sent,chosen⟩

end Quic.FramesOut.ARM64
