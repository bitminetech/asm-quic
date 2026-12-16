import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigGetRISCV64Geometry
import Proofs.QuicDerIntGetRISCV64Scalar

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_add)
open Quic.DerIntGet.RISCV64 (r reg fetchedStep fetchDecode observed scalar)

theorem CallFrame.keep {s : Invocation} {t : RAMMachine} (h : CallFrame s t) (q : Register)
    (hs : ¬ ScratchRegister q) (h1 : q ≠ .x1) (h2 : q ≠ .x2) :
    s.machine.regs.get? q = t.regs.get? q := by
  have frame := h.1 q hs
  rw [read_put_other _ _ _ _ h2, read_put_other _ _ _ _ h1] at frame
  exact frame

theorem CallFrame.start (s : Invocation) (x1 x2 : Address)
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

theorem CallFrame.transport {s : Invocation} {t u : RAMMachine} (h : CallFrame s t)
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

theorem CallFrame.protected {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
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

theorem trackedReg {s : Invocation} {t : RAMMachine} {q : Register} {v : RegisterType q}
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

theorem CallFrame.scratch {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : ScratchRegister q)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  have k := controls_put_scratch t q val hs
  exact h.transport (fun r hr _ _ => k r hr) (fun _ _ => rfl) (.refl t)
    (by rwa [← k .x1 (by simp [ScratchRegister])])
    (by rwa [← k .x2 (by simp [ScratchRegister])])

theorem CallFrame.bookkeeping {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : q = .x1 ∨ q = .x2)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  refine h.transport (fun r _ a b => (read_put_other _ _ _ _ (hs.elim
    (fun h => h ▸ a) (fun h => h ▸ b))).symm) (fun _ _ => rfl) (.refl t) ?_ ?_
  · rcases hs with rfl | rfl
    · rw [read_put]; rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2)]
  · rcases hs with rfl | rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x2 ≠ .x1)]
    · rw [read_put]; rfl

def AuxFrame (s t : RAMMachine) : Prop :=
  { t with regs := s.regs, mem := s.mem } = s

theorem AuxFrame.trans {s t u : RAMMachine} (h : AuxFrame s t) (k : AuxFrame t u) :
    AuxFrame s u := by
  unfold AuxFrame at h k ⊢
  exact (congrArg (fun m : RAMMachine => {m with regs := s.regs, mem := s.mem}) k).trans h

structure Active (g : Invocation) (t : RAMMachine) : Prop where
  frame : CallFrame g t
  x1 : (t.regs.get? .x1).isSome
  x2 : (t.regs.get? .x2).isSome
  aux : AuxFrame g.machine t

theorem activeStart {l g} (h : Loaded l g) : Active g g.machine := by
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (h.registers .x2 (by simp))
  exact ⟨CallFrame.start g _ sp h.link hsp, by rw [h.link]; rfl, by rw [hsp]; rfl, by cases g.machine; rfl⟩

theorem Active.update {g : Invocation} {t : RAMMachine} (h : Active g t)
    (q : Register) (val : RegisterType q) (owns : ScratchRegister q ∨ q = .x1 ∨ q = .x2) :
    Active g (put t q val) := by
  refine ⟨owns.elim (fun hs => h.frame.scratch q val hs h.x1 h.x2)
    (fun hs => h.frame.bookkeeping q val hs h.x1 h.x2), ?_, ?_, h.aux⟩
  · by_cases eq : q = .x1
    · subst q; rw [read_put]; rfl
    · rw [read_put_other _ _ _ _ (Ne.symm eq)]; exact h.x1
  · by_cases eq : q = .x2
    · subst q; rw [read_put]; rfl
    · rw [read_put_other _ _ _ _ (Ne.symm eq)]; exact h.x2

private theorem absentRead {s : RAMMachine} {q : Register} (none : s.regs.get? q = Option.none) :
    ∃ err, (LeanRV64D.readReg q).run s = .error err s := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind, show (get : SailM RAMMachine).run s = .ok s s from rfl]
  simp only [none]
  exact ⟨_, rfl⟩

/-- Translation mode inspects only mstatus and satp, with no RAM access. -/
theorem translationTransfer {t u : RAMMachine} {bits : Address} {mode : SATPMode}
    (mstatus : t.regs.get? .mstatus = some bits)
    (mstatus' : u.regs.get? .mstatus = some bits)
    (satp : t.regs.get? .satp = u.regs.get? .satp)
    (success : (translationMode .User).run t = .ok mode t) :
    (translationMode .User).run u = .ok mode u := by
  have m := run_read t .mstatus bits mstatus
  have m' := run_read u .mstatus bits mstatus'
  unfold translationMode at success ⊢
  have user : (Privilege.User == .Machine) = false := by decide
  simp only [user, Bool.false_eq_true, if_false, architecture, ↓run_bind, ↓run_pure, m, m'] at success ⊢
  have e : _get_Mstatus_SXL bits = 0#2 ∨ _get_Mstatus_SXL bits = 1#2 ∨
      _get_Mstatus_SXL bits = 2#2 ∨ _get_Mstatus_SXL bits = 3#2 := by bv_omega
  rcases e with e | e | e | e
  · rw [e] at success
    cases success
  · rw [e] at success ⊢
    simp only [architecture_bits_backwards, run_pure, run_bind] at success ⊢
    cases rt : t.regs.get? .satp with
    | none =>
      obtain ⟨_, fail⟩ := absentRead rt
      rw [fail] at success
      cases success
    | some val =>
      have r' := satp.symm.trans rt
      rw [run_read _ _ _ rt] at success
      rw [run_read _ _ _ r']
      simp only [] at success ⊢
      cases hm : satpMode_of_bits .RV32 (0#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb val 31 0))) with
      | none => rw [hm] at success; cases success
      | some value => rw [hm] at success; cases success; rfl
  · rw [e] at success ⊢
    simp only [architecture_bits_backwards, run_pure, run_bind] at success ⊢
    have check (s : RAMMachine) : (LeanRV64D.assert (Functions.xlen ≥b 64)
        "sys/vmem.sail:255.25-255.26").run s = .ok () s := rfl
    simp only [check] at success ⊢
    cases rt : t.regs.get? .satp with
    | none =>
      obtain ⟨_, fail⟩ := absentRead rt
      rw [fail] at success
      cases success
    | some val =>
      have r' := satp.symm.trans rt
      rw [run_read _ _ _ rt] at success
      rw [run_read _ _ _ r']
      simp only [] at success ⊢
      cases hm : satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 val)) with
      | none => rw [hm] at success; cases success
      | some value => rw [hm] at success; cases success; rfl
  · rw [e] at success
    cases success


theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ offsetsRISCV64) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have e := (by decide : ∀ j ∈ offsetsRISCV64, j % 2 = 0) offset inside
  have k := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : CallFrame s t) {offset : Nat}
    (inside : offset ∈ offsetsRISCV64) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  have mi := trackedReg frame (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have su := trackedReg frame (by simp [ScratchRegister]) (by decide) (by decide) h.supervisor
  have ma := trackedReg frame (by simp [ScratchRegister]) (by decide) (by decide) h.machineConfig
  have pr := trackedReg frame (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  exact fetch_decode _ _ _ offset inside atPC (alignedSite h offset inside) (zca_enabled t mi)
    (landing_pads_disabled t pr (user_landing_disabled t mi su ma)) mi (h.wrapperFetch t frame offset inside)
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

end Quic.DerSigGet.RISCV64
