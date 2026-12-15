import Proofs.QuicOnCloseRISCV64Active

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
def launchClose (s : RAMMachine) :=
  forward c (reasonArg c (errorArg c (requestArg c (clockArg c (slotArg c (prepared c s))))))
def argsTrace := [58,60,64,66,68,70].map (ev c.g.d)
def activeTrace := (testTrace c ++ gateTrace c) ++ markTrace c ++ argsTrace c

theorem reached (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    Route c t (activeTrace c) (launchClose c s) ∧ Kept c (launchClose c s) := by
  obtain ⟨r,k⟩ := markedRun c h p yes
  have conn : (prepared c s).regs.get? .x7 = some c.g.d.conn := by
    simp (disch := decide) only [prepared,reasoned,localValue,marked,writeFlag,markReg,
      flagReg,write,phase,setReg,wordRegs,read_put_other,p.conn]
  have state : (prepared c s).regs.get? .x12 = some c.g.d.d.b.state := by
    simp (disch := decide) only [prepared,reasoned,localValue,marked,writeFlag,markReg,
      flagReg,write,phase,setReg,wordRegs,read_put_other,p.state]
  have sp : (prepared c s).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [prepared,reasoned,localValue,marked,writeFlag,markReg,
      flagReg,write,phase,setReg,wordRegs,read_put_other,p.ptr]
  obtain ⟨a,k1⟩ := slotArgRun c k (read_put _ _ _) conn
  obtain ⟨b,k2⟩ := clockArgRun c k1 (read_put _ _ _) (by
    simp (disch := decide) only [slotArg,write,phase,setReg,read_put_other,state])
  obtain ⟨d,k3⟩ := requestArgRun c k2 (read_put _ _ _) (by
    simp (disch := decide) only [clockArg,slotArg,write,phase,setReg,read_put_other,sp]) (eventRead c h p yes)
  obtain ⟨e,k4⟩ := errorArgRun c k3 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨f,k5⟩ := reasonArgRun c k4 (read_put _ _ _) (by
    simp (disch := decide) only [errorArg,requestArg,clockArg,slotArg,write,phase,setReg,read_put_other,sp])
  obtain ⟨g,k6⟩ := forwardRun c k5 (read_put _ _ _)
  exact ⟨.append (.append p.route r) (.cons a (.cons b (.cons d (.cons e (.cons f g))))),k6⟩

end Quic.OnClose.RVBody
