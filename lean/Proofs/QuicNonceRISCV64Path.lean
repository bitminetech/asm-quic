import Proofs.QuicNonceRISCV64ALU
import Proofs.QuicNonceRISCV64LoopSites
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- A path can record observations at every instruction boundary while keeping
    its endpoint separate for composition. -/
inductive Path : RAMMachine → List RAMMachine → RAMMachine → Prop where
  | nil (s) : Path s [] s
  | cons {s t u rest} : (retireFetched executeSite).run s = .ok true t →
      Path t rest u → Path s (s :: rest) u

theorem Path.run {s t states} (h : Path s states t) :
    (retireSteps states.length).run s = .ok true t := by
  induction h with
  | nil => rfl
  | cons step rest ih => simpa only [List.length_cons, retireSteps, run_bind, step, if_true] using ih

theorem Path.append {s t u left right} (first : Path s left t) (second : Path t right u) :
    Path s (left ++ right) u := by
  induction first with
  | nil => exact second
  | cons step rest ih => exact .cons step (ih second)

theorem Path.prefix {s t states} (h : Path s states t) (i : Nat) (hi : i < states.length) :
    (retireSteps i).run s = .ok true states[i] := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons s t u rest step path ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hrest : i < rest.length := by simpa using hi
      simpa only [retireSteps, run_bind, step, if_true, List.getElem_cons_succ] using ih i hrest

@[simp] theorem advancePC (s : RAMMachine) (next : Address) (reg : Register) (v : RegisterType reg) :
    (advance s next reg v).regs.get? .PC = some next := read_put _ _ _

@[simp] theorem writePC (s : RAMMachine) (next : Address) :
    (afterWrite s next).regs.get? .PC = some next := read_put _ _ _

@[simp] theorem advanceValue (s : RAMMachine) (next : Address) (reg : Register) (v : RegisterType reg)
    (fresh : reg ≠ .PC) :
    (advance s next reg v).regs.get? reg = some v := by
  simpa only [advance, read_put_other _ _ _ _ fresh] using read_put (put s .nextPC next) reg v

@[simp] theorem advanceOther (s : RAMMachine) (next : Address) (reg q : Register)
    (v : RegisterType reg) (pc : q ≠ .PC) (nextPC : q ≠ .nextPC) (other : q ≠ reg) :
    (advance s next reg v).regs.get? q = s.regs.get? q := by
  simp only [advance, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ nextPC,
    read_put_other _ _ _ _ other]

@[simp] theorem writeOther (s : RAMMachine) (next : Address) (q : Register)
    (pc : q ≠ .PC) (nextPC : q ≠ .nextPC) :
    (afterWrite s next).regs.get? q = s.regs.get? q := by
  simp only [afterWrite, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ nextPC]

@[simp] theorem advanceMem (s : RAMMachine) (next : Address) (reg : Register) (v : RegisterType reg) :
    (advance s next reg v).mem = s.mem := rfl

@[simp] theorem writeMem (s : RAMMachine) (next : Address) :
    (afterWrite s next).mem = s.mem := rfl

@[simp] theorem patchWordRegs (s : RAMMachine) (p v : Address) : (patchWord s p v).regs = s.regs := rfl
@[simp] theorem patch32Regs (s : RAMMachine) (p : Address) (v : BitVec 32) :
    (patch32 s p v).regs = s.regs := rfl
@[simp] theorem patchByteRegs (s : RAMMachine) (p : Address) (v : BitVec 8) :
    (patchRAM s p v).regs = s.regs := rfl

end Quic.Nonce.RISCV64
