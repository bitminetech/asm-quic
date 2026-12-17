import Proofs.QuicShellWaitRISCV64Possible
noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine}
open Quic.ShellWait (Resources)

theorem readInput (e : Loaded c l p s) (f : Saved c p s t 13) {v : Word}
    (region : (Region.mk (c.physical v) 8).Valid)
    (apart : (Region.mk (c.physical v) 8).Disjoint c.frame) :
    word t (c.physical v) = word s (c.physical v) := by
  apply wordCongr
  intro i hi
  exact f.frame _ (apart _ (offset_in region
    (show inside ⟨c.physical v,8⟩ (c.physical v) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi))

theorem loadDeadline (e : Loaded c l p s) (f : At c p s t 13 30)
    (src : t.regs.get? .x11 = some p.deadline) (d : Word)
    (initial : word s (c.physical p.deadline) = d) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 30 4 .deadline]
      (update p t 30 4 .x18 d) ∧ At c p s (update p t 30 4 .x18 d) 13 34 := by
  refine regStep e f (by decide) (by decide) (decoded30 e f) _ _ (by decide)
    (by decide) (by decide) ?_ ?_
  · let u := stage p t 30 4
    have fu := f.toSaved.nextPC 30 4
    have src' := read11 u _ ((read_put_other _ .nextPC .x11 _ (by decide)).trans src)
    have grant := e.deadlineRead u fu.stable
    rw [readInput e fu e.deadlineCell.1 e.deadlineCell.2,initial] at grant
    change (execute_LOAD 0 (r 11) (r 18) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write18 u d)
    change (vmem_read (r 11) (0#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · simpa using grant
    · simpa using (e.geometry.deadline rfl).2.1
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 30 (by decide)]
    change (do let d ← t.regs.get? .x11
               pure (⟨plus p.entry 30,4,[(.read,d+0,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data]

structure Armed (c : Layout) (p : Key) (s : RAMMachine) (w : Resources) (t : RAMMachine) : Prop
    extends At c p s t 13 34 where
  arg : t.regs.get? .x9 = some p.arg
  deadline : t.regs.get? .x18 = some w.deadline

theorem armed (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w) :
    ∃ t, Segment (engine c p) p.ret s ((Wait.beginPlan p .linuxRV).take 16) t ∧ Armed c p s w t := by
  obtain ⟨v,pre,f⟩ := prologue e
  obtain ⟨mv,g⟩ := step28 e f.toAt p.arg ((f.regs _ (by decide)).trans e.arg)
  have ptr := (updateOther p v 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans
    ((f.regs _ (by decide)).trans e.deadline)
  obtain ⟨load,h⟩ := loadDeadline e g ptr w.deadline (Option.some.inj input.deadline)
  exact ⟨_,(pre.append mv).append load,h,
    (updateOther p _ 30 4 .x18 .x9 w.deadline (by decide) (by decide) (by decide)).trans
      (updateHit p v 28 2 .x9 p.arg (by decide)),updateHit _ _ 30 4 .x18 w.deadline (by decide)⟩

end Quic.ShellTime.RISCV64.WaitProof
