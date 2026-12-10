import Requirements.QuicGet24RISCV64Equal
import Proofs.QuicGet24RISCV64Call

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Observations read from actual successful restricted-dispatch prefixes. -/
def observedPC (steps : Nat) (s : RAMMachine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def observedReg (steps : Nat) (s : RAMMachine) (r : Register) : Option (RegisterType r) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? r
  | _ => none

def observedPCs (c : Context) : List (Option Address) :=
  [observedPC 0 c.p.entry, observedPC 1 c.p.entry, observedPC 2 c.p.entry,
   observedPC 3 c.p.entry, observedPC 4 c.p.entry, observedPC 5 c.p.entry,
   observedPC 6 c.p.entry, observedPC 7 c.p.entry, observedPC 8 c.p.entry,
   observedPC 9 c.p.entry]

def observedDataAddresses (c : Context) : List (Option Address) :=
  [observedReg 0 c.p.entry .x10,
   (observedReg 1 c.p.entry .x10).map (· + 1),
   (observedReg 2 c.p.entry .x10).map (· + 2),
   observedReg 7 c.p.entry .x11]

/-- Each PC in the static projection comes from a reached prefix state. -/
theorem observed_pcs_from_execution (c : Context) :
    observedPCs c = (observations c).1.map some := by
  have h := site_grants_from_entry c.p c.input c.output c.mapping c.footprint c.scope
    c.platform c.wordPlatform c.separate c.entry
  have ps := retire_call_prefixes c.p c.output h
  have p0 : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  simp only [observedPCs, observedPC, p0, ps.1, ps.2.1, ps.2.2.1, ps.2.2.2.1,
    ps.2.2.2.2.1, ps.2.2.2.2.2.1, ps.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.1,
    ps.2.2.2.2.2.2.2.2.1, c.entry.entryPC, observations, List.map_cons, List.map_nil]
  simp [call1, call2, call3, call4, call5, call6, call7, call8, call9, advance,
    put, Std.ExtDHashMap.get?_insert]

/-- Each data address is computed from the operand register in a reached
pre-instruction state and that decoded instruction's fixed immediate. -/
theorem observed_addresses_from_execution (c : Context) :
    observedDataAddresses c = (observations c).2.map some := by
  have h := site_grants_from_entry c.p c.input c.output c.mapping c.footprint c.scope
    c.platform c.wordPlatform c.separate c.entry
  have ps := retire_call_prefixes c.p c.output h
  have p0 : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  simp only [observedDataAddresses, observedReg, p0, ps.1, ps.2.1,
    ps.2.2.2.2.2.2.1, c.entry.inputReg, observations, List.map_cons, List.map_nil]
  simp [call1, call2, call3, call4, call5, call6, call7, advance, put,
    Std.ExtDHashMap.get?_insert, c.entry.inputReg, c.entry.outputReg]

end Quic.Get24.RISCV64
