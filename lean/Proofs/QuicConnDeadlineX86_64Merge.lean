import Proofs.QuicConnDeadlineX86_64Compute
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)


theorem skip {prior : Address} (k : Back c s (c.d.entry+39) prior) :
    ∃ t, Route c s (block c.d.toArgs 9) t ∧ Back c t (c.d.entry+178) prior := by
  let t : Cpu := {s with rip := c.d.entry+178}
  have canon : canonical (c.d.entry+178#64) = true := c.canon c.d.code (by simp [Data.texts]) _
    (member c.loans.codeValid (i := 178) (by rw [width];decide))
  have r : Route c s [(c.d.entry+39,none,none)] t := by
    refine quiet (i := 12) (op := ⟨.jmp (.rel 134),5⟩) (by decide) k.pc k.live k.mem rfl rfl ?_
    simp [step,Cpu.stopped,k.live,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,k.pc,canon,t]
  exact ⟨t,r,⟨⟨⟨k.mem,k.live,k.conn,k.node,k.wake,k.ambient,k.r13,k.r14,k.r15,k.savedr12,
    k.savedrbp,k.savedrbx,k.savedret⟩,rfl,k.sp,k.current⟩,k.zero⟩⟩

theorem lastCall {prior : Address} (k : Flow c s (c.d.entry+144) prior) :
    ∃ t, Route c s (block c.d.toArgs 7 ++ c.d.events os.profile 7 c.d.t.handshake prior) t ∧
      Back c t (c.d.entry+178) (WakeAt.deadline c.d.t.handshake prior) := by
  obtain ⟨u,timing,flow,word⟩ := compute k
  obtain ⟨t,call,back⟩ := call7 flow word
  have combined := Route.append timing call
  rw [← List.append_assoc,List.take_append_drop] at combined
  exact ⟨t,combined,back⟩

theorem schedule (c : Call os) :
    ∃ t xs, Route c c.s xs t ∧ Back c t (c.d.entry+178) c.d.result ∧
      trace os c.d.toArgs c.d.t.eligible = xs ++ block c.d.toArgs 11 := by
  obtain ⟨a,x,h⟩ := stateCheck (prepared c)
  have beginPath := Route.append (setup c) x
  rw [List.take_append_drop] at beginPath
  by_cases state : c.d.t.state = 5
  · rw [if_pos state] at h
    obtain ⟨b,r,k⟩ := call0 h
    obtain ⟨t,q,done⟩ := skip k
    refine ⟨t,_,.append beginPath (.append r q),?_,?_⟩
    · unfold Data.result reference Timers.eligible
      rw [if_pos state];exact done
    · unfold Timers.eligible;rw [if_pos state];rfl
  rw [if_neg state] at h
  obtain ⟨b,r,k⟩ := regular h
  obtain ⟨v,y,f⟩ := handshakeCheck k
  by_cases flags : c.d.t.flags &&& 16 = 0
  · rw [if_pos flags] at f
    obtain ⟨t,q,done⟩ := lastCall f.toFlow
    refine ⟨t,_,.append beginPath (.append (.append r y) q),?_,?_⟩
    · unfold Data.result reference Timers.eligible
      rw [if_neg state,if_pos flags];exact done
    · unfold Timers.eligible;rw [if_neg state,if_pos flags];rfl
  rw [if_neg flags] at f
  refine ⟨v,_,.append beginPath (.append r y),?_,?_⟩
  · unfold Data.result reference Timers.eligible
    rw [if_neg state,if_neg flags];exact f
  · unfold Timers.eligible;rw [if_neg state,if_neg flags]
    have eq : ∀ xs : List Obs, xs ++ [] = xs := List.append_nil
    unfold trace
    simp only [List.cons_append,List.nil_append,eq]
    rfl

end Quic.ConnDeadline.X86_64
