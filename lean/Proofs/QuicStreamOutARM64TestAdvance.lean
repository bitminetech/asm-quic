import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64TestStatus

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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def testAdvanceLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1140,4,[(.read,localPtr p b 64,16)]⟩,
   ⟨b.entry+1144,4,[]⟩]

theorem testAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (testAdvanceLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1140)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 64,16)) (show reads os.profile a.b (localPtr os.profile a.b 64) 16 from .inr (.inr (.inr (g.localInside (off := 64) (n := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testAdvance (e : Loaded l a) (h : Active a s 1140 q.wire.length)
    (eq : frameResult a.b (bytes a.initial.mem) q job = ans) (ok : ans.status = 0)
    (count : wordAt (bytes s.mem) (localPtr os.profile a.b 64) = BitVec.ofNat 64 ans.report.1)
    (amount : wordAt (bytes s.mem) (localPtr os.profile a.b 72) = BitVec.ofNat 64 ans.report.2)
    (selWord : reg s 24 = sel.word) :
    ∃ t, Path engine os.profile a.b (testAdvanceLog os.profile a.b) s t ∧
      Active a t (if reply ans = .deferred then 1216 else 1148) q.wire.length ∧
      bytes t.mem = bytes s.mem ∧ reg t 24 = sel.word ∧
      reg t 1 = BitVec.ofNat 64 ans.report.2 ∧ reg t 0 = BitVec.ofNat 64 ans.report.1 := by
  have g := e.geometry
  have check := replyAdvance eq ok
  have p0 : s.pc = a.b.entry + 1140 := h.pc
  have loc : s.sp+64 = localPtr os.profile a.b 64 := by rw [h.sp];cases os <;> rfl
  have high : s.sp+64+8 = localPtr os.profile a.b 72 := by
    rw [h.sp,BitVec.add_assoc];cases os <;> rfl
  have lo : s.mem.read64 (s.sp+64) = BitVec.ofNat 64 ans.report.1 := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (g.reportValid (d := 64) (by decide))]
    exact count
  have hi : s.mem.read64 (s.sp+64+8) = BitVec.ofNat 64 ans.report.2 := by
    rw [high,Quic.TPWrite.ARM64.read_word _ _ (g.reportValid (d := 72) (by decide))]
    exact amount
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst1140 s
  have r0 := at_inst1140 e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc];exact g.reportRead (by decide)))
    (h.frame.read e _ _ (by rw [high];exact g.reportRead (by decide)))
  change Path engine os.profile a.b [⟨a.b.entry+1140,4,[(.read,s.sp+64,16)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry + 1144 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1144 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (testAdvanceLog os.profile a.b) s (inst1144 u) :=
    r0.append r1
  have v1 : reg u 1 = BitVec.ofNat 64 ans.report.2 := hi
  rw [inst1144,v1] at path
  by_cases no : reply ans = .deferred
  · have target : u.pc+72 = a.b.entry+1216 := by rw [p1,BitVec.add_assoc];rfl
    rw [if_pos (check.mpr no),target] at path
    rw [if_pos no]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,selWord,hi,lo⟩
  · have target : u.pc+4 = a.b.entry+1148 := by rw [p1,BitVec.add_assoc];rfl
    rw [if_neg (mt check.mp no),target] at path
    rw [if_neg no]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,selWord,hi,lo⟩

end Quic.StreamOut.ARM64
