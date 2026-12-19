import Expected.QuicAppendInRISCV64
import Proofs.QuicAppendInBaseline
import Proofs.QuicTlsAppendRISCV64Aligned

noncomputable section
namespace Quic.AppendIn.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.TlsAppend Quic.RISCV64.LinuxRAM
open Quic.TlsAppend.RISCV64 (Guest)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nextPC (s : RAMMachine) (a b : Word) :
    put (put s .nextPC a) .nextPC b = put s .nextPC b := by
  have same : (s.regs.insert .nextPC a).insert .nextPC b = s.regs.insert .nextPC b := by
    apply Std.ExtDHashMap.ext_get?
    intro r
    by_cases eq : r = .nextPC
    · subst r
      simp
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm eq]
  simp only [put, same]

private theorem executeJump (s : RAMMachine) (pc fall : Word) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + imm.signExtend 64)) := by
  have edge := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [execute_JAL, get_next_pc, run_bind, run_pure,
    run_read s .PC pc atPC, run_read s .nextPC fall atNext,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, edge]
  rfl

private theorem tailView (i : Invocation .linuxRV) (s : Guest) :
    View target i s (atLeaf i s) := by
  let q := atLeaf i s
  have branchFrame : ResidentFrame s.footprint s.machine q.machine :=
    resident_trans (resident_put _ _ .nextPC _ (by simp [ScratchRegister]))
      (resident_put _ _ .PC _ (by simp [ScratchRegister]))
  have frame (t) (h : TlsAppend.RISCV64.frame q t) : TlsAppend.RISCV64.frame s t := by
    obtain ⟨shared, core, same⟩ := h
    refine ⟨resident_trans branchFrame shared, ?_, ?_⟩
    · exact congrArg (fun m : RAMMachine => {m with regs := s.machine.regs}) core
    · exact congrArg (fun g : Guest => {g with machine := s.machine}) same
  refine ⟨?_, rfl, rfl, frame, ?_⟩
  · change TlsAppend.RISCV64.alignedKey i.leaf s = TlsAppend.RISCV64.alignedKey i.leaf q
    have offset : TlsAppend.RISCV64.offsetWord q = TlsAppend.RISCV64.offsetWord s := by
      unfold TlsAppend.RISCV64.offsetWord TlsAppend.RISCV64.offsetAddress TlsAppend.RISCV64.reg
      simp (disch := decide) only [q, atLeaf, read_put_other]
      rfl
    unfold TlsAppend.RISCV64.alignedKey TlsAppend.RISCV64.key TlsAppend.RISCV64.afterPrefix
      TlsAppend.RISCV64.midway TlsAppend.RISCV64.advance
    rw [offset]
    simp (disch := decide) only [q, atLeaf, TlsAppend.RISCV64.reg, read_put, read_put_other,
      Option.getD_some]
    rfl
  · intro t h
    exact ⟨h.1, frame t h.2⟩

private theorem checked : CheckedTail target := by
  intro i s entry
  have h : Ready i s := entry.ready
  let q := atLeaf i s
  let pc := i.wrapper.actualEntry
  let dest := i.leaf.actualEntry
  let inst := instruction.JAL ((-14336 : BitVec 21), .Regidx 0)
  have initial := frame_refl s.footprint s.machine
  have fetch := fetch_from_mapping pc lowHalf highHalf h.pc
    (halfword_aligned_of_toNat pc h.aligned) (zca_of_frame initial h.misa)
    (initialFetchGranules_to_fetchGranules h.fetch)
  have landing := landing_disabled_of_frame initial h.misa h.senvcfg h.menvcfg h.user
  have pause : (currentlyEnabled .Ext_Zihintpause).run s.machine = .ok true s.machine := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  have decoded : (encdec_backwards (highHalf ++ lowHalf)).run s.machine = .ok inst s.machine := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, pause, landing, ↓reduceIte]
    rfl
  have uncompressed : isRVC lowHalf = false := by decide
  have parsed : TlsAppend.RISCV64.fetchDecode.run s.machine = .ok (some inst) s.machine := by
    simp only [TlsAppend.RISCV64.fetchDecode, run_bind, fetch, uncompressed, Bool.false_eq_true,
      if_false, decoded, run_pure]
  let staged := put s.machine .nextPC (pc + 4#64)
  let after := put staged .nextPC dest
  have aligned : Sail.BitVec.access dest 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have := h.leaf.entryAligned
    change dest.toNat % 4 = 0 at this
    omega
  have staging := frame_put s.footprint s.machine .nextPC (pc + 4#64) (by simp [ScratchRegister])
  have stagedPC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have displacement : pc + (-14336 : BitVec 21).signExtend 64 = dest :=
    destination_of_tail i
  have effect : (execute inst).run staged = .ok (.Retire_Success ()) after := by
    change (execute_JAL (-14336) (.Regidx 0)).run staged = _
    have edge := executeJump staged pc (pc + 4#64) (-14336) stagedPC (read_put _ _ _)
      (displacement.symm ▸ aligned) (zca_of_frame staging h.misa)
    rw [displacement] at edge
    exact edge
  have retired := retire_decoded execute 4 inst pc dest h.pc effect (read_put staged .nextPC dest)
  have retiredGuest : put after .PC dest = q.machine := by
    change put (put (put s.machine .nextPC (pc + 4#64)) .nextPC dest) .PC dest =
      put (put s.machine .nextPC dest) .PC dest
    rw [nextPC]
  rw [retiredGuest] at retired
  have observed : (TlsAppend.RISCV64.observe inst).run s.machine = .ok (headEvent i) s.machine := by
    simp only [TlsAppend.RISCV64.observe, inst, get_arch_pc, run_bind, run_read _ .PC _ h.pc, run_pure]
    rfl
  have ran : fetchedStep.run s.machine = .ok (some (headEvent i)) q.machine := by
    simp only [fetchedStep, run_bind, parsed, observed, retired, if_true, run_pure]
  refine ⟨q, ⟨?_, ran, rfl⟩, h.leaf, tailView i s, ?_⟩
  · intro same
    exact first_return entry (Option.some.inj (h.pc.symm.trans same))
  · intro e t step
    obtain ⟨_, ran', outside⟩ := step
    obtain ⟨event, cpu⟩ := EStateM.Result.ok.inj (ran'.symm.trans ran)
    refine ⟨Option.some.inj event, ?_⟩
    have ambient := congrArg (fun g : Guest => {g with machine := q.machine}) outside
    change {t with machine := q.machine} = q at ambient
    rw [← cpu] at ambient
    exact ambient

theorem linux_equal : LinuxExpected :=
  Quic.AppendIn.completed _ TlsAppend.RISCV64.linux_aligned_equal checked

end Quic.AppendIn.RISCV64
