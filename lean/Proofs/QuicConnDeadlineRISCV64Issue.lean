import Proofs.QuicConnDeadlineRISCV64Quiet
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


open Quic.Lookup.RVBody (move_into)
open Quic.CloseTimer.RISCV64 (jump_link)
open Sail.ConcurrencyInterfaceV1.PreSail

def launch (c : Call) (s : RAMMachine) (j : Fin 8) (fall : Nat) :=
  setReg (setReg (setReg (phase c s fall) .nextPC c.g.d.target) .x1
    (c.g.d.resume .linuxRV j)) .PC c.g.d.target

theorem issue (j : Fin 8) (idx i : Nat) (delta : BitVec 21)
    (hi : idx+1 < sites.length)
    (off : (sites[idx]'(by omega)).offset = i)
    (off' : sites[idx+1].offset = i+2)
    (site : i ∈ Linked.offsets .linuxRV) (site' : i+2 ∈ Linked.offsets .linuxRV)
    (compressed : isRVC (halfword i) = true) (std : isRVC (halfword (i+2)) = false)
    (mv : (sites[idx]'(by omega)).decoded = .C_MV (.Regidx 11,.Regidx 19))
    (br : sites[idx+1].decoded = .JAL (delta,.Regidx 1))
    (idle : ∀ pc s, observe pc i s = (pc,none,none))
    (idle' : ∀ pc s, observe pc (i+2) s = (pc,none,none))
    (dest : atByte c.g.d.entry (i+2) + delta.signExtend 64 = c.g.d.target)
    (link : atByte c.g.d.entry (i+6) = c.g.d.resume .linuxRV j)
    {prior time : Address}
    (k : Flow c s (atByte c.g.d.entry i) prior)
    (input : s.regs.get? .x10 = some (c.g.d.candidate .linuxRV j))
    (word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV j) 8 = time) :
    ∃ t, Route c s ([ev c.g.d i,ev c.g.d (i+2)] ++ c.g.d.events .linuxRV j time prior) t ∧
      Back c t (atByte c.g.d.entry (i+6)) (WakeAt.deadline time prior) := by
  let a := write c s (i+2) .x11 c.g.d.wake
  have pair : Route c s [ev c.g.d i] a ∧ Kept c a := by
    refine quiet (j := idx) (i := i) (fall := i+2) (r := .x11) (by omega) off site
      (by rw [compressed];rfl) mv idle (by simp [scratch,ScratchRegister]) k.pc k.mem ?_
    have get : (phase c s (i+2)).regs.get? .x19 = some c.g.d.wake :=
      (read_put_other _ _ _ _ (by decide)).trans k.wake
    apply move_into (.Regidx 19) (.Regidx 11) c.g.d.wake _ rfl
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ get]
  let q := phase c a (i+6)
  let b := launch c a j (i+6)
  have h := pair.2.phaseAt (i+6)
  have jump : Route c a [ev c.g.d (i+2)] b := by
    refine tick (i := i+2) (t := setReg (setReg q .nextPC c.g.d.target) .x1
      (c.g.d.resume .linuxRV j)) (idx+1) hi off' site' (read_put _ _ _) pair.2.st
      (i+6) (by simp [std]) _ (idle' _ _) (fun _ _ bad => by cases bad)
      (fun _ _ bad => by cases bad) ?_ ?_
    · have pc : q.regs.get? .PC = some (atByte c.g.d.entry (i+2)) :=
        (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
      have effect := jump_link delta _ (atByte c.g.d.entry (i+6)) pc (read_put _ _ _)
        (by rw [dest,fixedTarget];decide +kernel) (c.grants.controls _ h.st).2.2.2.2.2.2.1
      rw [dest,link] at effect
      rw [br];exact effect
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have kept : Kept c b := (((h.set .nextPC _ (by simp [scratch,ScratchRegister])).set .x1 _
    (by simp)).set .PC _ (by simp [scratch,ScratchRegister]))
  have pre : Preserved c b := by
    refine carry k.toPreserved kept rfl ?_ ?_ ?_
    all_goals simp (disch := decide) only [b,launch,a,write,phase,setReg,read_put_other]
  have ready : Ready c j time prior b := by
    refine ⟨kept.st,read_put _ _ _,?_,?_,?_,?_,word,k.current,k.init⟩
    all_goals simp (disch := decide) only [b,launch,a,write,phase,setReg,read_put_other,read_put,k.sp,input]
  obtain ⟨t,run,back⟩ := callWake ready pre
  rw [link]
  exact ⟨t,.append (.cons pair.1 jump) run,back⟩

end Quic.ConnDeadline.RVBody
