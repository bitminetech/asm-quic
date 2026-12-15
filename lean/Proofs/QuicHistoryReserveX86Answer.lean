import Proofs.QuicHistoryReserveReply
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86AllocBlock

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

def replyEvents (k : Public) :=
  [cpu k 277 5 (some ((Offset (frame k.b).base 48),8)) none,
                 cpu k 282 3 none none,
                 cpu k 285 6 none none]

theorem readReply {data : Bytes} (h : Invariant c .allocated data s) :
    ∃ t, At c data (if selection c.d.l.resources = none then 448 else 291) t ∧
      Registers c t .allocated ∧ t.regs.rax = answer c.d ∧ Route c s (replyEvents c.d.key) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,ptr⟩ := regs
  have hs : At c data 277 s := ⟨ready,pc⟩
  obtain ⟨p₁,h₁⟩ := loadLocal .rax 40 5 (by decide) hs 70 (by decide) rfl rfl rfl
  have eq : c.d.allocBuffers.payload = Offset (fp c.d.b) 40 := by
    change slot c.d.b os.profile (argumentOffset os.profile+8) = _
    unfold slot
    rw [stackFrame,show argumentOffset os.profile = 40 by cases os <;> rfl]
    simp only [Offset,stack,fp];bv_omega
  have val : localWord c s 40 = answer c.d := by
    unfold localWord
    rw [← eq,read8View _ _ (answerValid c.d),ptr];rfl
  let a := {s with regs := s.regs.set .rax (localWord c s 40), rip := Offset c.d.b.entry 282}
  let b := {a.undefBit.2 with flags := Flags.logic .q a.regs.rax a.undefBit.1 a.undefBit.2.flags, rip := a.rip+3}
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have mid : Route c a [cpu c.d.key 282 3 none none] b := by
    refine tick (i := 71) (op := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩)
      (by decide) rfl ready.live ready.code.caller rfl rfl ?_ ?_
    · simp [Safe]
    · have live : a.ms = none := ready.live
      simp [b,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,mask,Cpu.undefBit]
  have flag : Cc.eval .e b.flags = true ↔ selection c.d.l.resources = none := by
    have z : Cc.eval .e b.flags = (a.regs.rax == 0) := by
      simp [b,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    rw [z,beq_iff_eq,show a.regs.rax = _ from val,answerZero]
  have pb : b.rip = Offset c.d.b.entry 285 := by
    change Offset c.d.b.entry 282 + 3 = _
    unfold Offset;bv_omega
  let pos := if selection c.d.l.resources = none then 448 else 291
  let t := {b with rip := Offset c.d.b.entry pos}
  have last : Route c b [cpu c.d.key 285 6 none none] t := by
    refine tick (i := 72) (op := ⟨.jcc .e 157,6⟩) (by decide) pb ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (b.rip,6,none,none) = (_ : Access)
      rw [pb];rfl
    · simp [Safe]
    · have live : b.ms = none := ready.live
      have yes : b.rip+6#64+157#64 = Offset c.d.b.entry 448 := by rw [pb];unfold Offset;bv_omega
      have no : b.rip+6#64 = Offset c.d.b.entry 291 := by rw [pb];unfold Offset;bv_omega
      have canon : canonical (Offset c.d.b.entry 448) = true := canonicalAt c 448 (by decide)
      by_cases ok : selection c.d.l.resources = none
      · simp [t,pos,step,Cpu.stopped,live,Op.lockIllegal,flag.mpr ok,Cpu.setRipChecked,yes,canon,ok]
      · have f := Bool.eq_false_iff.mpr (mt flag.mp ok)
        simp [t,pos,step,Cpu.stopped,live,Op.lockIllegal,f,Cpu.setRip,no,ok]
  exact ⟨t,⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,
    rfl⟩,⟨r₁,r₂,r₃,r₄,r₅,ptr⟩,val,p₁.cons (mid.cons last)⟩

theorem missed (no : selection c.d.l.resources = none)
    (h : Invariant c .allocated ((response c.d.a).after c.d.a.readByte) s) :
    Reaches c s .returned .failure c.d.a.readByte := by
  obtain ⟨t,ht,_,_,path⟩ := readReply h
  rw [if_pos no,noChange no] at ht
  have pick : c.d.key.pick = none := (publicSelection c.d.l).trans no
  have route : Route c s (events os c.d.key .returned) t := by
    unfold events;rw [pick];exact path
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ route trivial


end Quic.HistoryReserve.X86_64
