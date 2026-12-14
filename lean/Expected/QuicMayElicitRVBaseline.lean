import Expected.QuicMayElicitRVExecution
import Expected.QuicMayElicitRVTrace

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract
open Quic.RingFree.RISCV64 (CallState LoadedEntry observedPCs observedAddresses retireSteps)
open Resources Contract

def observedRing (p : CallState) : Observations :=
  let pcs := observedPCs p
  let data := observedAddresses p
  (Quic.RingFree.Registered.fetchSites .linuxRV).zipIdx.map fun (site, i) => do
    let pc ← pcs[i]!
    let fetch := Event.mk .fetch pc site.2
    if i = 1 then return [fetch, ⟨.read, ← data[0]!, 8⟩]
    if i = 2 then return [fetch, ⟨.read, ← data[1]!, 8⟩]
    if i = 4 then return [fetch, ⟨.write, ← data[2]!, 8⟩]
    return [fetch]

structure Invocation where
  load : Load .linuxRV
  args : Args
  writable : Address → Prop

def executed (a : Args) (obs : Observations) (t : RAMMachine) : Prop :=
  ∃ c u r, (prefixSteps 8).run a.initial = .ok true c ∧
    (retireFetched RVCall.dispatch).run c = .ok true u ∧
    (retireSteps 7).run u = .ok true r ∧ (suffixSteps 34).run r = .ok true t ∧
    obs = prefixObs a ++ observedRing (ringArgs a u) ++ suffixObs r

def admittedCall (a : Invocation) : Prop :=
  ∀ c u, (prefixSteps 8).run a.args.initial = .ok true c →
    (retireFetched RVCall.dispatch).run c = .ok true u →
    ∃ ctx, LoadedEntry a.load ⟨ctx, u⟩ ∧ ctx.p = ringArgs a.args u

/-- The platform supplies the virtual leases, including ordinary RAM and
the absence of writable aliases under translation. The execution proof
separately checks the actual physical writes and the surviving return slot. -/
def physicalSeparation (a : Args) : Prop :=
  ∀ k ∈ stackOffsets, ∀ i j, i < 8 → j < 8 →
    dest a k + BitVec.ofNat 64 i ≠ a.physical a.out + BitVec.ofNat 64 j

def machine : Machine .linuxRV where
  Entry := Invocation
  State := RAMMachine
  image := bytes.map UInt8.ofBitVec
  load := Invocation.load
  publicKey := fun a => gateKey a.args
  input := fun a => entryInput a.args
  grant := fun a mode => match mode with
    | .read => a.args.mapping.readable
    | .write => a.writable
    | .fetch => a.args.mapping.executable
  ready := fun a => ExecutionEntry a.load a.args ∧ physicalSeparation a.args
  run := fun a => executed a.args
  callee := admittedCall
  status := fun t => t.regs.get? .x10
  returned := fun a t => t.regs.get? .PC = some a.args.ra ∧ t.regs.get? .x1 = some a.args.ra ∧
    t.regs.get? .x2 = some a.args.sp ∧ ABI a.args t
  exactMemory := fun a t v => t.mem = (patchWord (afterRing a.args) (a.args.physical a.args.out) v).mem
  byte := fun a t i => t.mem[(a.args.physical a.args.out + BitVec.ofNat 64 i).toNat]?
  unchanged := fun a t => t.mem = a.args.initial.mem

def LinuxExpected := Baseline.Equal machine.Requirements

end Quic.MayElicit.RVImage
