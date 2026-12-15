import Proofs.QuicHistoryReserveReply
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64AllocBlock

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def replyEvents (k : Public) :=
  [cpu k 61 (some (.read,(Offset (fp k.b) 104),8)),
                 cpu k 62 none]

theorem readReply {data : Bytes} (h : Invariant c .allocated data s) :
    ∃ t, At c data (if selection c.d.l.resources = none then 95 else 63) t ∧
      Registers c t .allocated ∧ reg t 0 = answer c.d ∧ Route c s (replyEvents c.d.key) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,ptr⟩ := regs
  let q := (set s 0 (answer c.d)).advancePC
  have eq : c.d.allocBuffers.payload = s.sp + 104 := by
    change slot c.d.b os.profile (argumentOffset os.profile+8) = _
    rw [spIs ready,show argumentOffset os.profile = 96 by cases os <;> rfl];rfl
  have fit : inside (frame c.d.b) (s.sp+104) 8 := by
    rw [← eq,← frameIs os]
    exact (answerSlot os.profile).within c.d
  have first : Route c s [cpu c.d.key 61 (some (.read,Offset (fp c.d.b) 104,8))] q := by
    refine tick (i := 61) (op := .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104))
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ ?_ ?_
    · change Event.caller s.pc (some (.read,s.sp+104,8)) = _
      rw [pc,ready.sp];rfl
    · exact .inr (.inr (ready.sp ▸ fit))
    · change (if !s.spAligned then _ else _) = _
      rw [spOK ready]
      change (if !(s.mem.canRead (s.sp+104) 8) then _
        else (set s 0 (s.mem.read64 (s.sp+104))).advancePC) = _
      rw [ready.permission.stackRead _ _ fit,← eq,read8View _ _ (answerValid c.d),ptr]
      rfl
  have pq : q.pc = address c.d.b.entry 62 := by
    change s.pc+4 = _
    rw [show s.pc = address c.d.b.entry 61 from pc,nextAddress]
  let pos := if selection c.d.l.resources = none then 95 else 63
  let t := q.setPC (address c.d.b.entry pos)
  have last : Route c q [cpu c.d.key 62 none] t := by
    refine tick (i := 62) (op := .cbz .W64 false (.gpr 0) 132)
      (by decide) pq ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pq];rfl
    · change (if answer c.d == 0 then q.setPC (q.pc+132) else q.setPC (q.pc+4)) = _
      have yes : address c.d.b.entry 62 + 132 = address c.d.b.entry 95 := by unfold address;bv_omega
      simp only [beq_iff_eq,answerZero,pq,yes,nextAddress,t,pos]
      split <;> rfl
  exact ⟨t,⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,
    rfl⟩,⟨r₁,r₂,r₃,r₄,r₅,ptr⟩,rfl,first.cons last⟩

theorem missed (no : selection c.d.l.resources = none)
    (h : Invariant c .allocated ((response c.d.a).after c.d.a.readByte) s) :
    Reaches c s .returned .failure c.d.a.readByte := by
  obtain ⟨t,ht,_,_,path⟩ := readReply h
  rw [if_pos no,noChange no] at ht
  have pick : c.d.key.pick = none := (publicSelection c.d.l).trans no
  have route : Route c s (events os c.d.key .returned) t := by
    unfold events;rw [pick];exact path
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ route trivial


end Quic.HistoryReserve.ARM64
