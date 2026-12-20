import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86GuardSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def offsetLog (b : Buffers) : List Event :=
  [⟨b.entry+88,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+92,4,[]⟩,
   ⟨b.entry+96,6,[]⟩]

theorem offsetScope (e : Loaded l a) : Scoped os.profile a.b (offsetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetGuard (e : Loaded l a) (h : Active a s 88) :
    ∃ t, Path engine os.profile a.b (offsetLog a.b) s t ∧
      Active a t (if representable a.b.q then 102 else 501) := by
  have g := e.geometry
  have same {v : Address} (hit : inside a.b.args v 8) := h.bank.requestWord g
    (prior := a.initial.mem.readSize .q)
    (after := s.mem.readSize .q)
    (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)
    (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid) hit
  let u := inst88 s
  let v := inst92 u
  have r0 := at_inst88 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+92 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst92 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+96 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst96 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (offsetLog a.b) s (inst96 v) := by
    have p0 : s.rip = a.b.entry+88 := h.pc
    simpa [offsetLog,observe,Ea.addr,Ea.offset,Regs.get,h.request,p0,p1,p2] using
      r0.append (r1.append r2)
  let z := s.mem.readSize .q s.regs.r13 >>> 48
  have zero : z = 0 ↔ representable a.b.q := by
    unfold z
    rw [h.request,same g.firstArg,e.fields.offset]
    exact highZero _
  have flag : Cc.ne.eval v.flags = true ↔ ¬z = 0 := by
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    change (!Value.isZero .q z) = true ↔ _
    simp [Value.isZero,Value.trunc,Size.mask,mask]
  rw [inst96] at path
  simp only [flag,zero] at path
  by_cases cond : representable a.b.q
  · have target : v.rip+6 = a.b.entry+102 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [cond,not_true_eq_false,if_true,if_false,target] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.direction,h.ambient⟩
  · have target : v.rip+6+399 = a.b.entry+501 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+501) = true :=
      (e.executable _ (g.site (d := 501) (by rw [size os];decide))).2
    simp only [cond,not_false_eq_true,if_true,if_false,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.direction,h.ambient⟩

end Quic.StreamFrame.X86_64
