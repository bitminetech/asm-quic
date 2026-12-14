import Expected.QuicMayElicitRVCall
import Proofs.RISCV64LinuxRAM
import Proofs.QuicRingFreeRVBaseline

noncomputable section
namespace Quic.MayElicit.RVCall

open LeanRV64D LeanRV64D.Functions Quic.RISCV64.LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem fetched_call : CallExpected := by
  intro m s h
  let staged := put s .nextPC (pc + 4)
  let entered := put (put staged .nextPC target) .x1 (pc + 4)
  have ft : (fetch ()).run s = .ok (.F_Base encoded) s := by
    have aligned : is_aligned_vaddr (.Virtaddr pc) 4 = true := by decide +kernel
    have grant : FetchGranules m s pc 0xb0ef 0x9a0f := by
      refine ⟨fun _ => ⟨h.read, h.image⟩, ?_, ?_⟩ <;> simp [aligned]
    exact fetch_from_mapping pc 0xb0ef 0x9a0f h.atCall (by decide +kernel)
      (zca_enabled s h.isa) grant
  have dec : (encdec_backwards encoded).run s =
      .ok (.JAL (-0x4e60, .Regidx 1)) s := by
    have disabled := landing_pads_disabled s h.user
      (user_landing_disabled s h.isa h.supervisor h.machine)
    unfold encoded encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, decodeReg, pauseEnabled, disabled, ↓reduceIte]
    rfl
  have before : staged.regs.get? .PC = some pc :=
    (read_put_other s .nextPC .PC _ (by decide)).trans h.atCall
  have link : (get_next_pc ()).run staged = .ok (pc + 4) staged :=
    run_read staged .nextPC _ (read_put s .nextPC _)
  have write (q : RAMMachine) :
      (wX_bits (.Regidx 1) (pc + 4)).run q = .ok () (put q .x1 (pc + 4)) := rfl
  have jump : pc + sign_extend (m := 64) (-0x4e60 : BitVec 21) = target := by decide +kernel
  have branch := permit_jump staged target (by decide +kernel) (zca_after_nextPC s _ h.isa)
  have effect : (dispatch (.JAL (-0x4e60, .Regidx 1))).run staged =
      .ok (.Retire_Success ()) entered := by
    simp only [dispatch, execute_JAL, run_bind, run_pure, link,
      run_read staged .PC pc before, jump, branch, write]
    rfl
  have npc : entered.regs.get? .nextPC = some target := by
    unfold entered
    rw [read_put_other _ .x1 .nextPC _ (by decide)]
    exact read_put _ _ _
  refine ⟨retire_base dispatch encoded _ pc target h.atCall ft dec effect npc, read_put _ _ _, ?_, rfl⟩
  unfold afterCall
  rw [read_put_other _ .PC .x1 _ (by decide)]
  exact read_put _ _ _

open Quic.RingFree.RISCV64 Quic.RingFree.Registered

theorem nested_call : NestedExpected := by
  intro load ctx s gateSP connection input atCall grant
  let start : State := ⟨ctx, afterCall s pc target⟩
  obtain ⟨step, dest, resume, _⟩ := fetched_call _ _ atCall
  rcases grant with ⟨admitted, atRing, atSite, _, _, _, count, capacity⟩
  have fixed := load.elfFixed (by simp)
  have site : load.actualCall = pc := by rw [load.callIdentity, atSite, fixed]; rfl
  have address : load.actualEntry = target := by rw [load.entryIdentity, atRing, fixed]; rfl
  obtain ⟨t, ran⟩ := linux_equal.terminationAndBounds.1 load start admitted
  have returned := linux_equal.callingConvention.2 load start _ t admitted ran
  have status := linux_equal.referenceStatus load start _ t admitted ran
  have stored := linux_equal.referenceOutput load start _ t admitted ran
  have value : RingCutpoint input (registered.word start) := by
    unfold RingCutpoint Machine.word result
    change registered.count start = _ at count
    change registered.capacity start = _ at capacity
    rw [count, capacity]
  refine ⟨afterCall s pc target, t, registered.word start, step, ?_, resume, ran.2.1,
    ?_, status, value, stored.2⟩
  · rw [address]
    exact dest
  · rw [← site]
    exact returned.1

end Quic.MayElicit.RVCall
