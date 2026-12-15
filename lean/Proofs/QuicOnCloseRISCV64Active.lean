import Proofs.QuicOnCloseRISCV64Skip

noncomputable section
namespace Quic.OnClose.RVBody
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
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def marked (s : RAMMachine) := writeFlag c (markReg c (flagReg c s))
def prepared (s : RAMMachine) := reasoned c (marked c s)
def markTrace := [42,46,50,54,56].map (ev c.g.d)

theorem markedRun (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    Route c s (markTrace c) (prepared c s) ∧ Kept c (prepared c s) := by
  have pc := p.pc
  rw [gateSite,if_neg (Nat.not_le.mpr yes.2)] at pc
  have v := (view c p.mem _).trans (flagValue c h yes.1)
  obtain ⟨a,k1⟩ := flagRun c p.kept pc p.conn v yes.1
  obtain ⟨b,k2⟩ := markRun c k1 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have addr : (markReg c (flagReg c s)).regs.get? .x7 = some c.g.d.conn := by
    simp (disch := decide) only [markReg,flagReg,write,phase,setReg,read_put_other,p.conn]
  obtain ⟨d,k3⟩ := writeFlagRun c k2 (read_put _ _ _) addr
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) yes.1 yes
  have sp : (marked c s).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [marked,writeFlag,markReg,flagReg,write,phase,setReg,wordRegs,read_put_other,p.ptr]
  obtain ⟨e,k4⟩ := reasonRun c k3 (read_put _ _ _) sp
  exact ⟨.cons a (.cons b (.cons d e)),k4⟩

theorem eventRead (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    mappedBytes (mapping c.g (prepared c s)) (c.g.d.base+16) 8 = c.g.d.event := by
  have flag := stillSaved c (markReg c (flagReg c s)) yes.1
  have prior := (view c p.mem _).trans (eventWord c h)
  refine (mappedOther c (phase c (localValue c (marked c s)) 58) c.g.d.base (c.g.d.base+16)
    1 (low c).1 ?_).trans (flag.trans prior)
  intro i hi j hj bad
  unfold atByte at bad
  have eq : BitVec.ofNat 64 i = 16#64 + BitVec.ofNat 64 j := by bv_omega
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at val
  omega

end Quic.OnClose.RVBody
