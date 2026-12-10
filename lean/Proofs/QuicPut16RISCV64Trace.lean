import Requirements.QuicPut16RISCV64Equal
import Proofs.QuicPut16RISCV64Entry

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem run_bind' {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_pure' {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

/-- Observe a register in a state reached by the actual fetched retirements. -/
def reachedReg (c : Context) (n : Nat) (r : Register) : Option (RegisterType r) :=
  match (retireSteps n).run c.state with
  | .ok true s => s.regs.get? r
  | _ => none

def reachedObservations (c : Context) : List (Option Address) × List (Option Address) :=
  ((List.range 7).map (fun n => reachedReg c n .PC),
   [reachedReg c 0 .x10, reachedReg c 2 .x11,
    reachedReg c 3 .x10, (reachedReg c 4 .x11).map (· + 1)])

set_option linter.unusedSimpArgs false in
theorem reached_observations_match (c : Context) :
    reachedObservations c = ((observations c).1.map some, (observations c).2.map some) := by
  let value := (mappedBytes c.mapping c.input 4).zeroExtend 64
  let low := (mappedBytes c.mapping c.input 1).zeroExtend 64
  let s1 := afterLoad32 c.state c.pc value
  let s2 := afterShift8 s1 c.pc value
  let s3 := afterStore0 s2 c.pc c.physical0 ((value >>> 8).truncate 8)
  let s4 := afterLoad8 s3 c.pc low
  let s5 := afterStore1 s4 c.pc c.physical1 (low.truncate 8)
  let s6 := afterZero s5 c.pc
  have h0 : (retireFetched executeSite).run c.state = .ok true s1 :=
    entry_load32 c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  have h1 : (retireFetched executeSite).run s1 = .ok true s2 :=
    entry_shift8 c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  have h2 : (retireFetched executeSite).run s2 = .ok true s3 :=
    entry_store0 c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  have h3 : (retireFetched executeSite).run s3 = .ok true s4 :=
    entry_load8 c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  have h4 : (retireFetched executeSite).run s4 = .ok true s5 :=
    entry_store1 c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  have h5 : (retireFetched executeSite).run s5 = .ok true s6 :=
    entry_zero c.state c.pc c.input c.output c.physical0 c.physical1 c.target c.mapping c.footprint c.scope c.entry
  simp only [reachedObservations, observations, List.range_succ, List.range_zero,
    List.map_append, List.map_cons, List.map_nil, reachedReg, retireSteps, run_bind',
    h0, h1, h2, h3, h4, h5, ↓reduceIte, run_pure']
  simp [s1, s2, s3, s4, s5, s6, afterLoad32, afterShift8, afterStore0,
    afterLoad8, afterStore1, afterZero, Quic.RISCV64.LinuxRAM.put, patchRAM, c.entry.atPC,
    c.entry.argInput, c.entry.argOutput, Std.ExtDHashMap.get?_insert]

theorem reached_observations_public (a b : Context) (pub : PublicEquivalent a b) :
    reachedObservations a = reachedObservations b := by
  rw [reached_observations_match a, reached_observations_match b]
  rcases pub with ⟨hpc, hi, ho⟩
  simp [observations, hpc, hi, ho]

#print axioms reached_observations_match
end Quic.Put16.RISCV64
