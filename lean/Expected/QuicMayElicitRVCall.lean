import Models.QuicMayElicitRVCall
import Expected.QuicMayElicitLinked
import Expected.QuicRingFreeRVBaseline

noncomputable section
namespace Quic.MayElicit.RVCall

open LeanRV64D Quic.RISCV64.LinuxRAM

def pc := (coordinates .linuxRV).call
def target := (coordinates .linuxRV).ring
def encoded : BitVec 32 := 0x9a0fb0ef

/-- Linux ET_EXEC at zero slide. The four aligned instruction bytes are
    executable ordinary RAM. No post-fetch state is assumed. -/
structure Entry (m : LinuxMapping) (s : RAMMachine) : Prop where
  atCall : s.regs.get? .PC = some pc
  isa : s.regs.get? .misa = some 0x800000000014112d#64
  user : s.regs.get? .cur_privilege = some .User
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  executable : ∀ i : Fin 4, m.executable (pc + BitVec.ofNat 64 i)
  read : OrdinaryRead m s pc 4 (.InstructionFetch ())
  image : mappedBytes m pc 4 = encoded

def CallExpected : Prop :=
  ∀ m s, Entry m s →
    (retireFetched dispatch).run s = .ok true (afterCall s pc target) ∧
    (afterCall s pc target).regs.get? .PC = some target ∧
    (afterCall s pc target).regs.get? .x1 = some (pc + 4) ∧
    (afterCall s pc target).mem = s.mem

open Quic.RingFree.RISCV64 Quic.Put24.Contract

/-- Scoped composition. The gate prefix still owes the callee's entry grants
    on the concrete state produced by the call. No callee outcome is assumed. -/
def NestedExpected : Prop :=
  ∀ (load : Load .linuxRV) (ctx : Context) (s : RAMMachine) gateSP connection input,
    Entry ctx.mapping s →
    RingEntry registered load (⟨ctx, afterCall s pc target⟩ : State) gateSP connection input →
    ∃ (u : RAMMachine) (t : State) (ring : Word),
      (retireFetched dispatch).run s = .ok true u ∧
      u.regs.get? .PC = some load.actualEntry ∧ u.regs.get? .x1 = some (pc + 4) ∧
      (retireSteps 7).run u = .ok true t.machine ∧
      t.machine.regs.get? .PC = some (pc + 4) ∧ t.machine.regs.get? .x10 = some 0 ∧
      RingCutpoint input ring ∧
      (∀ i, i < 8 → registered.outputBytes (⟨ctx, u⟩ : State) t i =
        some ((ring >>> (8 * i)).setWidth 8))

end Quic.MayElicit.RVCall
