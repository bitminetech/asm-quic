import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Record

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.Space.Registered (result validIndex)
theorem spaceValue {n : Nat} (small : n < 3) : result (w n) = w (spaceOffset n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

open Quic.Space.RISCV64 (call1 call2 call3 call4 call5 call6 call7 value observedReg retirement_prefixes retireSteps)

theorem spaceSeen (c : Quic.Space.RISCV64.Context) (valid : validIndex c.p.index)
    (pc : c.p.pc = g.base-2544) (x : c.p.input = slot g 112) (y : c.p.output = slot g 120) :
    Quic.Space.RISCV64.events ⟨c,c.p.entry⟩ = spaceTrace g.key := by
  obtain ⟨one,two,three,four,five,six,_⟩ := retirement_prefixes c valid
  have zero : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  unfold Quic.Space.RISCV64.events
  dsimp only
  simp only [show List.range 7 = [0,1,2,3,4,5,6] by decide, List.map_cons, List.map_nil]
  simp [observedReg,zero,one,two,three,four,five,six,c.pc,c.inputReg,c.outputReg,call1,call2,call3,
    call4,call5,call6,Quic.Space.RISCV64.advance,put,Std.ExtDHashMap.get?_insert,patchWord,patchRAM,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide,pc,x,y,spaceTrace] <;> exact ⟨⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl⟩

theorem SpaceArgs.returned (f : SpaceArgs g d m) (h : Platform g) :
    ∃ t, Chain g m (spaceTrace g.key) t ∧ Config g d t ∧ At g t 176 ∧
      g.word t (slot g 120) = w (spaceOffset g.a.q.space) := by
  let c := f.context h
  have entry : c.p.pc = g.base-2544 := rfl
  have link : c.p.target = spot g 176 := rfl
  have idx : c.p.index = w g.a.q.space := rfl
  have small := h.valid.layout.spaceBound
  have valid : validIndex c.p.index := by rw [idx,validIndex,wn (by omega)];exact small
  obtain ⟨_,_,_,_,_,_,run⟩ := retirement_prefixes c valid
  have path := Chain.space (g := g) c entry link valid run (spacePath h.toGrants c entry valid)
  rw [spaceSeen c valid entry rfl rfl] at path
  let t := call7 c.p
  have keep (r : Register) (hr : KeptByLeaf r) : t.regs.get? r = m.regs.get? r := by
    have no : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 ∧ r ≠ .x12 := by
      refine ⟨?_,?_,?_,?_⟩
      all_goals intro eq;subst r;rcases hr with no|inside
      all_goals first | exact no (by decide) | revert inside;decide
    change (call7 c.p).regs.get? r = c.p.entry.regs.get? r
    simp [call7,call6,call5,call4,call3,call2,call1,Quic.Space.RISCV64.advance,
      patchWord,patchRAM,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
      put,Std.ExtDHashMap.get?_insert,Ne.symm no.1,Ne.symm no.2.1,Ne.symm no.2.2.1,Ne.symm no.2.2.2] <;> rfl
  have mem : t.mem = (patchWord m (savePhys g 15) (value c.p)).mem := rfl
  rw [value,Quic.Space.Registered.arithmetic _ valid,idx,spaceValue small] at mem
  obtain ⟨next,out⟩ := f.toConfig.returned h.toGrants (t := t) (val := w (spaceOffset g.a.q.space)) mem keep
  exact ⟨t,path,next,read_put _ _ _,out⟩

end Quic.DropSpaceRecords.RISCV64
