import Proofs.QuicConnDeadlineRISCV64Setup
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

open Quic.CloseTimer.RISCV64 (wordRegs)
variable (c : Call)

theorem peekSet (s : RAMMachine) (r : Register) (v : RegisterType r) (i : Nat) :
    peek c (setReg s r v) i = peek c s i := rfl

theorem wakeSet (s : RAMMachine) (r : Register) (v : RegisterType r) :
    mappedBytes (mapping c.g (setReg s r v)) c.g.d.wake 8 =
      mappedBytes (mapping c.g s) c.g.d.wake 8 := rfl

theorem prepared : Flow c (a8 c) (c.g.d.entry+16) c.g.d.prior := by
  refine ⟨⟨(setup c).2,?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_⟩
  · have h1 : initialized c (a1 c) := c.grants.initialized
    have h2 : initialized c (a2 c) := spillInit c (s := phase c (a1 c) 4) h1 0 c.g.d.ret (by decide) (by decide)
    have h3 : initialized c (a3 c) := spillInit c (s := phase c (a2 c) 6) h2 8 (reg c.g.s .x9) (by decide) (by decide)
    have h4 : initialized c (a4 c) := spillInit c (s := phase c (a3 c) 8) h3 16 (reg c.g.s .x18) (by decide) (by decide)
    exact spillInit c (s := phase c (a4 c) 10) h4 24 (reg c.g.s .x19) (by decide) (by decide)
  · simp (disch := decide) only [a8,a7,a6,write,phase,setReg,read_put,read_put_other]
  · simp (disch := decide) only [a8,a7,write,phase,setReg,read_put,read_put_other]
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · rw [← BitVec.add_zero c.g.d.base]; change peek c (a8 c) 0 = _
    simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,write,phase,peekSet,peekSelf,peekOther]
  · change peek c (a8 c) 8 = _
    simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,write,phase,peekSet,peekSelf,peekOther]
  · change peek c (a8 c) 16 = _
    simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,write,phase,peekSet,peekSelf,peekOther]
  · change peek c (a8 c) 24 = _
    simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,write,phase,peekSet,peekSelf,peekOther]
  · simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,a1,write,phase,spill,setReg,read_put,
      read_put_other,wordRegs]
  · simp (disch := decide) only [a8,a7,a6,a5,a4,a3,a2,a1,write,phase,wakeSet,wakeOther,c.grants.prior]

end Quic.ConnDeadline.RVBody
