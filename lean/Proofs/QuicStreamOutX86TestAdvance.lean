import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86TestStatus

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def testAdvanceLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1268,5,[(.read,localPtr p b 72,8)]⟩,
   ⟨b.entry+1273,3,[]⟩,
   ⟨b.entry+1276,2,[]⟩]

theorem testAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (testAdvanceLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1268)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 72,8)) (g.reportRead (d := 72) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1273)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testAdvance (e : Loaded l a) (h : Active a s 1268 q.wire.length)
    (eq : frameResult a.b (bytes a.initial.mem) q job = ans) (ok : ans.status = 0)
    (count : wordAt (bytes s.mem) (localPtr os.profile a.b 64) = BitVec.ofNat 64 ans.report.1)
    (amount : wordAt (bytes s.mem) (localPtr os.profile a.b 72) = BitVec.ofNat 64 ans.report.2)
    (selWord : tag.setWidth 32 = sel.word.setWidth 32) :
    ∃ t, Path engine os.profile a.b (testAdvanceLog os.profile a.b) s t ∧
      Active a t (if reply ans = .deferred then 1339 else 1278) q.wire.length ∧
      bytes t.mem = bytes s.mem ∧ tag.setWidth 32 = sel.word.setWidth 32 ∧
      t.regs.rdx = BitVec.ofNat 64 ans.report.2 := by
  have g := e.geometry
  have check := replyAdvance eq ok
  have p0 : s.rip = a.b.entry + 1268 := h.pc
  have loc : s.regs.rsp+72 = localPtr os.profile a.b 72 := by rw [h.sp];cases os <;> rfl
  have read : s.mem.readSize .q (s.regs.rsp+72) = BitVec.ofNat 64 ans.report.2 := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (g.reportValid (d := 72) (by decide))]
    exact amount
  let u := inst1268 s
  have r0 := at_inst1268 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+72,8)]⟩] s u at r0
  rw [p0,loc] at r0
  have p1 : u.rip = a.b.entry + 1273 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1273 u
  have r1 := at_inst1273 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u v at r1
  rw [p1] at r1
  have p2 : v.rip = a.b.entry + 1276 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1276 (s := v) e h.frame h.live p2
  change Path engine os.profile a.b [⟨v.rip,2,[]⟩] v (inst1276 v) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (testAdvanceLog os.profile a.b) s (inst1276 v) :=
    r0.append (r1.append r2)
  have branch : Cc.e.eval v.flags = decide (reply ans = .deferred) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+72)) u.undefBit.1 u.flags) = _
    rw [logicZero,read];exact decide_eq_decide.mpr check
  rw [inst1276,branch] at path
  by_cases no : reply ans = .deferred
  · have target : v.rip+2+61 = a.b.entry+1339 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos no,no,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,selWord,read⟩
  · have target : v.rip+2 = a.b.entry+1278 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg no,no,if_false,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,selWord,read⟩

end Quic.StreamOut.X86_64
