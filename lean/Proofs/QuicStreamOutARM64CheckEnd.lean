import Proofs.QuicStreamOutLiveWords
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64RetrySites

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

open Arm64
theorem DataAt.words {i : Nat} (e : Loaded l a) (src : DataAt a s i q) :
    LiveWords a.b q s.mem.read64 := by
  obtain ⟨_,m,bank,data⟩ := src
  have prior : Views a.initial.mem.read64 (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok
  have now : Views s.mem.read64 (bytes s.mem) := fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok
  exact data.live e.geometry bank prior now e.fields

def checkEndLog (b : Buffers) : List Event :=
  [⟨b.entry+924,4,[(.read,b.stream+96,16)]⟩,
   ⟨b.entry+928,4,[]⟩,
   ⟨b.entry+932,4,[]⟩]

theorem checkEndScope (e : Loaded l a) : Scoped os.profile a.b (checkEndLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 924)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+96,16)) (show reads os.profile a.b (a.b.stream+96) 16 from
        .inl (subinside g.streamRange (inside_offset g.slot (d := 96) (by change 96+16 ≤ 352;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 928)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 932)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem checkEnd (e : Loaded l a) (src : DataAt a s 924 q) :
    ∃ t, Path engine os.profile a.b (checkEndLog a.b) s t ∧
      DataAt a t (if q.sent < a.b.q.queue.written then 968 else 936) q ∧
      reg t 11 = BitVec.ofNat 64 a.b.q.queue.written := by
  have h := src.1
  have data := src.words e
  have p0 : s.pc = a.b.entry+924 := h.pc
  have sent : (s.mem.read64 (reg s 20+96+8)).toNat = q.sent := by
    rw [h.stream,BitVec.add_assoc];exact data.sent
  have last : (s.mem.read64 (reg s 20+96)).toNat = a.b.q.queue.written := by
    rw [h.stream];exact data.written
  have high : reg s 20+96+8 = a.b.stream+104 := by rw [h.stream,BitVec.add_assoc];rfl
  let u := inst924 s
  have r0 := at_inst924 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl (e.geometry.streamRead (i := 96) (by decide))))
    (h.frame.read e _ _ (by rw [high];exact .inl (e.geometry.streamRead (i := 104) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+924,4,[(.read,reg s 20+96,16)]⟩] s u at r0
  rw [h.stream] at r0
  have p1 : u.pc = a.b.entry+928 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst928 u
  have r1 := at_inst928 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+928,4,[]⟩] u v at r1
  have p2 : v.pc = a.b.entry+932 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst932 (s := v) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+932,4,[]⟩] v (inst932 v) at r2
  have path : Path engine os.profile a.b (checkEndLog a.b) s (inst932 v) :=
    r0.append (r1.append r2)
  have branch : ConditionHolds .CC v.pstate = decide (q.sent < a.b.q.queue.written) := by
    change ConditionHolds .CC (AddWithCarry64 (s.mem.read64 (reg s 20+96+8)) (~~~(s.mem.read64 (reg s 20+96))) true).2 = _
    rw [unsignedBelow,sent,last]
  rw [inst932,branch] at path
  by_cases lt : q.sent < a.b.q.queue.written
  · have target : v.pc+36 = a.b.entry+968 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos lt,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩ rfl,wordFromNat last⟩
  · have target : v.pc+4 = a.b.entry+936 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg lt,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩ rfl,wordFromNat last⟩

end Quic.StreamOut.ARM64
