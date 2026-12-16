import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigPutRISCV64Decode
import Proofs.QuicDerIntPutRISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address event readAt writeAt)
open Quic.DerIntPut.RISCV64 (Guest r reg view scalar observed advance setPCs inStage)

theorem Executes.append {a b s t u} (left : Executes a s t) (right : Executes b t u) :
    Executes (a ++ b) s u := by
  induction left with
  | stop => exact right
  | next pc run _ ih => exact .next pc run (ih right)

theorem Executes.unique {a b s t u target}
    (ha : Executes a s t) (hb : Executes b s u)
    (ta : t.regs.get? .PC = some target) (tb : u.regs.get? .PC = some target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  induction ha generalizing b u with
  | stop s =>
    cases hb with
    | stop => exact ⟨rfl, rfl⟩
    | next pc _ _ => exact False.elim (nb _ (by simp) (Option.some.inj (pc.symm.trans ta)))
  | next pc h rest ih =>
    cases hb with
    | stop => exact False.elim (na _ (by simp) (Option.some.inj (pc.symm.trans tb)))
    | next _ h' rest' =>
      obtain ⟨eq1, eq2⟩ := EStateM.Result.ok.inj (h.symm.trans h')
      cases Option.some.inj eq1
      cases eq2
      obtain ⟨rfl, rfl⟩ := ih rest' ta tb (fun e he => na e (by simp [he]))
        (fun e he => nb e (by simp [he]))
      exact ⟨rfl, rfl⟩

theorem CallFrame.keep {s : Guest} {t : RAMMachine} (h : CallFrame s t) (q : Register)
    (hs : ¬ ScratchRegister q) (h1 : q ≠ .x1) (h2 : q ≠ .x2) :
    s.machine.regs.get? q = t.regs.get? q := by
  have frame := h.1 q hs
  rw [read_put_other _ _ _ _ h2, read_put_other _ _ _ _ h1] at frame
  exact frame

theorem CallFrame.start (s : Guest) (x1 x2 : Address)
    (h1 : s.machine.regs.get? .x1 = some x1) (h2 : s.machine.regs.get? .x2 = some x2) :
    CallFrame s s.machine := by
  constructor
  · intro q _
    by_cases eq1 : q = .x1
    · subst q
      rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2), read_put, h1]
      simp [reg, h1]
    · by_cases eq2 : q = .x2
      · subst q
        rw [read_put, h2]
        simp [reg, h2]
      · rw [read_put_other _ _ _ _ eq2, read_put_other _ _ _ _ eq1]
  · intro _ _; rfl
  · intro _ h; exact h

theorem CallFrame.transport {s : Guest} {t u : RAMMachine} (h : CallFrame s t)
    (ctl : ∀ q, ¬ ScratchRegister q → q ≠ .x1 → q ≠ .x2 → t.regs.get? q = u.regs.get? q)
    (mem : ∀ i, s.footprint i → t.mem[i]? = u.mem[i]?)
    (retains : RetainsRAM t u)
    (x1 : (u.regs.get? .x1).isSome) (x2 : (u.regs.get? .x2).isSome) : CallFrame s u := by
  constructor
  · intro q hs
    by_cases e1 : q = .x1
    · subst q
      rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2), read_put]
      unfold reg
      cases ht : u.regs.get? .x1 <;> simp_all
    · by_cases e2 : q = .x2
      · subst q
        rw [read_put]
        unfold reg
        cases ht : u.regs.get? .x2 <;> simp_all
      · rw [read_put_other _ _ _ _ e2, read_put_other _ _ _ _ e1, h.keep q hs e1 e2, ctl q hs e1 e2]
  · exact fun i hi => (h.2 i hi).trans (mem i hi)
  · intro i hi; exact retains i (h.retains i hi)

theorem CallFrame.protected {s : Guest} {t : RAMMachine} (h : CallFrame s t)
    (x1 : t.regs.get? .x1 = s.machine.regs.get? .x1)
    (x2 : t.regs.get? .x2 = s.machine.regs.get? .x2) :
    ResidentFrame s.footprint s.machine t := by
  refine ⟨?_, h.2, h.retains⟩
  intro q hs
  by_cases h1 : q = .x1
  · subst q; exact x1.symm
  by_cases h2 : q = .x2
  · subst q; exact x2.symm
  exact h.keep q hs h1 h2

theorem trackedReg {s : Guest} {t : RAMMachine} {q : Register} {v : RegisterType q}
    (h : CallFrame s t) (hs : ¬ ScratchRegister q) (h1 : q ≠ .x1) (h2 : q ≠ .x2)
    (atStart : s.machine.regs.get? q = some v) : t.regs.get? q = some v :=
  (h.keep q hs h1 h2).symm.trans atStart

theorem stepFinish {s t : RAMMachine} {pc next : Address} {width : Nat}
    {ins : instruction} {access : Access} (atPC : s.regs.get? .PC = some pc)
    (decoded : fetchDecode.run s = .ok (some (width, ins)) s)
    (seen : (observed ins).run s = .ok access s)
    (effect : (scalar ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    fetchedStep.run s = .ok (some access) (put t .PC next) := by
  simp only [fetchedStep, run_bind, decoded, seen, retire_decoded scalar width ins pc next atPC effect atNext,
    ↓reduceIte, run_pure]

theorem nextAddress (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ offsetsRISCV64) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have e : offset % 2 = 0 := fetchExtent offset inside |>.1
  have k := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : CallFrame s t) {offset : Nat}
    (inside : offset ∈ offsetsRISCV64) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  let normalized := put (put s.machine .x1 (reg t .x1)) .x2 (reg t .x2)
  have keep {q : Register} {v : RegisterType q} (hs : ¬ ScratchRegister q) (h1 : q ≠ .x1) (h2 : q ≠ .x2)
      (atStart : s.machine.regs.get? q = some v) : normalized.regs.get? q = some v := by
    rw [read_put_other _ _ _ _ h2, read_put_other _ _ _ _ h1]
    exact atStart
  have mi := keep (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have su := keep (by simp [ScratchRegister]) (by decide) (by decide) h.supervisor
  have ma := keep (by simp [ScratchRegister]) (by decide) (by decide) h.machineConfig
  have pr := keep (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  exact fetchImage _ _ _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame.protectedFrame mi)
    (landing_disabled_of_frame frame.protectedFrame mi su ma pr)
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans mi) (h.wrapperFetch t frame offset inside)

theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address} {e : Access}
    (fr : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    (observation : (observed ins).run t = .ok e t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry (i+width))) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some e) (put after .PC next) := by
  apply stepFinish (width := width) pc _ observation _ nextPC
  · rw [decodedSite h fr site pc, encoding]
  · rwa [nextAddress]

end Quic.DerSigPut.RISCV64
