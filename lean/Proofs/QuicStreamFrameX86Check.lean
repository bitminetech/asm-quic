import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Active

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


def checkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+74,5,[(.read,localPtr p b 120,8)]⟩,
   ⟨b.entry+79,3,[]⟩,
   ⟨b.entry+82,6,[]⟩]

theorem checkScope (e : Loaded l a) : Scoped os.profile a.b (checkLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 74)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 120,8)) (show reads os.profile a.b (localPtr os.profile a.b 120) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 120) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 79)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 82)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkGate (e : Loaded l a) (h : AfterGate a s) :
    ∃ t, Path engine os.profile a.b (checkLog os.profile a.b) s t ∧
      Active a t (if admitted a.b.q then 88 else 479) := by
  have g := e.geometry
  have hit := g.localInside (off := 120) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 120).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+120 = localPtr os.profile a.b 120 := by
    rw [h.sp];exact localCell 120
  have data : s.mem.readSize .q (s.regs.rsp+120) = decision a.b := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact h.result
  let u := inst74 s
  let v := inst79 u
  have r0 := at_inst74 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+79 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst79 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+82 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst82 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkLog os.profile a.b) s (inst82 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+120,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !admitted a.b.q := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision a.b := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq]
    cases admitted a.b.q <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst82,flag] at path
  cases allow : admitted a.b.q
  · have target : v.rip+6+391 = a.b.entry+479 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+479) = true :=
      (e.executable _ (g.site (d := 479) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.direction,h.ambient⟩
  · have target : v.rip+6 = a.b.entry+88 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.direction,h.ambient⟩

end Quic.StreamFrame.X86_64
