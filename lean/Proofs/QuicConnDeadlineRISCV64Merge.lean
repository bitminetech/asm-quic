import Proofs.QuicConnDeadlineRISCV64Compute
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


private theorem executeJump (s : RAMMachine) (pc fall : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (setReg s .nextPC (pc + imm.signExtend 64)) := by
  have edge := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [execute_JAL, get_next_pc, run_bind, run_pure,
    run_read s .PC pc atPC, run_read s .nextPC fall atNext,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, edge]
  rfl

theorem skip {prior : Address} (k : Back c s (c.g.d.entry+36) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 9) t ∧ Back c t (c.g.d.entry+160) prior := by
  let q := phase c s 38
  have aq := k.mem.phaseAt 38
  have zca := (c.grants.controls q aq.st).2.2.2.2.2.2.1
  have pq : q.regs.get? .PC = some (atByte c.g.d.entry 36) :=
    (read_put_other _ _ _ _ (by decide)).trans k.pc
  have jump : atByte c.g.d.entry 36 + (124 : BitVec 21).signExtend 64 =
      atByte c.g.d.entry 160 := by unfold atByte;rw [BitVec.add_assoc];rfl
  have effect := executeJump q _ (atByte c.g.d.entry 38) 124 pq (read_put _ _ _)
    (by rw [jump];exact alignedCode c (by decide)) zca
  rw [jump] at effect
  refine ⟨_,tick (i := 36) (t := phase c q 160) (e := ev c.g.d 36)
    14 (by decide) rfl (by decide) k.pc k.mem.st 38 (by decide +kernel)
    (atByte c.g.d.entry 160) rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    effect (read_put _ _ _),
    ⟨⟨carry k.toPreserved ((aq.phaseAt 160).set .PC _ (by simp [scratch,ScratchRegister])) rfl ?_ ?_ ?_,
      read_put _ _ _,?_,k.current⟩,?_⟩⟩
  all_goals simp (disch := decide) only [q,phase,setReg,read_put_other,k.sp,k.zero]

theorem lastCall {prior : Address} (k : Flow c s (c.g.d.entry+126) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 7 ++ c.g.d.events .linuxRV 7 c.g.d.t.handshake prior) t ∧
      Back c t (c.g.d.entry+160) (WakeAt.deadline c.g.d.t.handshake prior) := by
  obtain ⟨u,timing,flow,word⟩ := compute k
  obtain ⟨t,call,back⟩ := call7 flow word
  have combined := Route.append timing call
  rw [← List.append_assoc,List.take_append_drop] at combined
  exact ⟨t,combined,back⟩

theorem schedule (c : Call) :
    ∃ t xs, Route c c.g.s xs t ∧ Back c t (c.g.d.entry+160) c.g.d.result ∧
      trace c.g.d.toArgs c.g.d.t.eligible = xs ++ block c.g.d.toArgs 11 := by
  obtain ⟨a,x,h⟩ := stateCheck (prepared c)
  have beginPath := Route.append (setup c).1 x
  rw [List.take_append_drop] at beginPath
  by_cases state : c.g.d.t.state = 5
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
  by_cases flags : c.g.d.t.flags &&& 16 = 0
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

end Quic.ConnDeadline.RVBody
