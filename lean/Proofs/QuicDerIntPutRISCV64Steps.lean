import Proofs.RISCV64ResidentTriple
import Expected.QuicDerIntPutRISCV64Baseline
import Proofs.QuicDerIntPutRISCV64Decode
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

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
      have eq := (EStateM.Result.ok.inj (h.symm.trans h'))
      obtain ⟨eq1, eq2⟩ := eq
      cases Option.some.inj eq1
      cases eq2
      obtain ⟨rfl, rfl⟩ := ih rest' ta tb (fun e he => na e (by simp [he]))
        (fun e he => nb e (by simp [he]))
      exact ⟨rfl, rfl⟩

private theorem overwriteNext (s : RAMMachine) (old a : Address) :
    put (put s .nextPC old) .nextPC a = put s .nextPC a := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]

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

theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ sites) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have e : offset % 2 = 0 := (fetch_extent offset inside).1
  have k := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ResidentFrame s.footprint s.machine t) {offset : Nat}
    (inside : offset ∈ sites) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  exact fetch_decode _ t _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame.protectedFrame h.misa)
    (landing_disabled_of_frame frame.protectedFrame h.misa h.supervisor h.machineConfig h.mode)
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa)
    (h.fetch t frame offset inside)

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ResidentFrame footprint s (advance s reg value pc) :=
  resident_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ResidentFrame footprint s (setPCs s pc) :=
  resident_trans (resident_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (resident_put footprint _ .PC pc (by simp [ScratchRegister]))

private theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ResidentFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.translationMode t frame.1
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    ⟨mode, atMode⟩⟩
private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 15)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 15) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
private theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x12 = some address)
    (source : s.regs.get? .x15 = some data) :
    (execute_STORE 0 (r 15) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 15)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access



private theorem nextAddress (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem atAdvance (t : RAMMachine) (r : Register) (v : RegisterType r) (a : Address) :
    (advance t r v a).regs.get? .PC = some a := read_put _ _ _

theorem atSetPCs (t : RAMMachine) (a : Address) :
    (setPCs t a).regs.get? .PC = some a := read_put _ _ _

theorem inStage (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (neq : r ≠ Register.nextPC) (read : s.regs.get? r = some v) :
    (put s .nextPC pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ neq).trans read

private theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i width : Nat} {ins : instruction} {next : Address}
    (fr : ResidentFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    (observation : (observed ins).run t = .ok (event l.actualEntry i) t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some (event l.actualEntry i)) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]

inductive AddAt : Nat → Nat → BitVec 12 → BitVec 5 → BitVec 5 → Register → Prop
  | init : AddAt 0 4 32 0 13 .x13
  | one : AddAt 4 2 1 0 16 .x16
  | trimPtr : AddAt 16 2 1 10 10 .x10
  | trimCnt : AddAt 18 2 (-1) 13 13 .x13
  | tag : AddAt 22 2 2 0 15 .x15
  | high : AddAt 30 4 128 0 16 .x16
  | pad : AddAt 42 2 1 15 15 .x15
  | offset3 : AddAt 48 2 3 11 11 .x11
  | offset2 : AddAt 56 2 2 11 11 .x11
  | total : AddAt 58 2 2 15 15 .x15
  | copySrc : AddAt 70 2 1 10 10 .x10
  | copyDst : AddAt 72 2 1 11 11 .x11
  | copyCnt : AddAt 74 2 (-1) 13 13 .x13
  | result : AddAt 78 2 0 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i w imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address)
    (rx : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+w))) =
      .ok value (put t .nextPC (address l.actualEntry (i+w)))) :
    Executes [event l.actualEntry i] t
      (advance t reg (convert.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (w, .ITYPE (imm, r src, r dst, .ADDI)) := by cases site <;> rfl
  unfold advance
  refine ordinaryStep h fr member pc enc ?_ ?_ ?_
  · simp only [observed, run_bind, readPC, run_pure]
    rfl
  · rw [nextAddress]
    cases site <;> simp only [scalar, execute_ITYPE, run_bind, run_pure, rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

theorem stepLoad {l s} (h : Loaded l s) {t : RAMMachine} {j i : Nat} (inSpan : j < 32)
    (site : i = 6 ∨ i = 62)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (ptr : t.regs.get? .x10 = some (address (key l s).src j)) :
    Executes [readAt l.actualEntry i (address (key l s).src j) 1] t
      (advance t .x14 ((liveByte s t (address (key l s).src j)).zeroExtend 64) (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  obtain ⟨grant, transform⟩ := h.sourceRead staged f' j inSpan
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok (address (key l s).src j) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 0) src
    (by simpa using transform) m mode hm mp user hmode (by simpa using grant)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (liveByte s t (address (key l s).src j))) staged := by
    simpa [mappedBytes] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok (address (key l s).src j) t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 14, true, 1))).run t =
      .ok (readAt l.actualEntry i (address (key l s).src j) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have member : i ∈ sites := by rcases site with rfl | rfl <;> decide
  have enc : expandedAt i = some (4, .LOAD (0, r 10, r 14, true, 1)) := by
    rcases site with rfl | rfl <;> rfl
  have decoded := (decodedSite h f member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 14) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x14 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepStoreWord {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 60))
    (ptr : t.regs.get? .x12 = some (key l s).written) (data : t.regs.get? .x15 = some v) :
    Executes [writeAt l.actualEntry 60 (key l s).written 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 62)) (s.physicalAt (key l s).written) v)
        .PC (address l.actualEntry 62)) := by
  let staged := put t .nextPC (address l.actualEntry 62)
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 60) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok (key l s).written t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r 15, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 60 (key l s).written 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 60) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact store64_mapped staged _ _ v (h.lengthWrite staged f')
      h.geometry.writtenAligned (inStage t _ _ _ (by decide) ptr)
      (inStage t _ _ _ (by decide) data)
  · exact read_put _ _ _

private theorem storeByteEffect (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (word base physical : Address)
    (atDst : (rX_bits dst).run s = .ok base s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryByteWrite s (base + sign_extend (m := 64) imm) physical) :
    (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (word.truncate 8)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  have write := registerByteWrite dst (off := sign_extend (m := 64) imm) (physical := physical) atDst
    grant (word.truncate 8)
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

inductive StoreAt : Nat → BitVec 12 → BitVec 5 → Prop
  | tag : StoreAt 24 0 15
  | pad : StoreAt 38 2 0
  | paddedLength : StoreAt 44 1 15
  | length : StoreAt 52 1 15
  | copy : StoreAt 66 0 14

theorem stepStoreByte {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {imm : BitVec 12} {rs : BitVec 5} (site : StoreAt i imm rs) (within : j < 35)
    (frame : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (base word : Address)
    (pointer : t.regs.get? .x11 = some base)
    (source : ∀ next, (rX_bits (r rs)).run (put t .nextPC next) = .ok word (put t .nextPC next))
    (addr : base + sign_extend (m := 64) imm = address (key l s).dst j) :
    Executes [writeAt l.actualEntry i (address (key l s).dst j) 1] t
      (put (patchRAM (put t .nextPC (address l.actualEntry (i+4)))
        (s.physicalAt (address (key l s).dst j)) (word.truncate 8)) .PC (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have ptr : (rX_bits (r 11)).run staged = .ok base staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) pointer)]
  have atPtr : (rX_bits (r 11)).run t = .ok base t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ pointer]
  have grant := h.destinationWrite staged f' j within
  have seen : (observed (.STORE (imm, r rs, r 11, 1))).run t =
      .ok (writeAt l.actualEntry i (address (key l s).dst j) 1) t := by
    have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, atPtr, run_pure, addr]
    rfl
  have member : i ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (4, .STORE (imm, r rs, r 11, 1)) := by cases site <;> rfl
  have decoded := (decodedSite h frame member pc).trans (congrArg (fun x => EStateM.Result.ok x t) enc)
  have effect := storeByteEffect staged (r rs) (r 11) imm word base _ ptr
    (source (address l.actualEntry (i+4))) (addr.symm ▸ grant)
  refine .next pc (stepFinish pc decoded seen ?_ ?_) (.stop _)
  · rw [nextAddress]
    rw [addr] at effect
    exact effect
  · exact read_put _ _ _

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ResidentFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (w, .BTYPE (delta, r a, r b, rel)))
    (destination : Address) (taken : Bool)
    (effect : ∀ staged, staged = put t .nextPC (address l.actualEntry (i+w)) →
      (execute_BTYPE delta (r a) (r b) rel).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC destination else staged)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if taken then destination else address l.actualEntry (i+w))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observed (.BTYPE (delta, r a, r b, rel))).run t = .ok (event l.actualEntry i) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have decoded : fetchDecode.run t = .ok (some (w, .BTYPE (delta, r a, r b, rel))) t :=
    (decodedSite h f inside pc).trans (congrArg (fun x => EStateM.Result.ok x t) encoding)
  cases taken
  · apply stepFinish pc decoded seen
    · rw [nextAddress]
      exact effect _ rfl
    · exact read_put _ _ _
  · have atNext := read_put (put t .nextPC (address l.actualEntry (i+w))) .nextPC destination
    have exec := stepFinish pc decoded seen
      (by rw [nextAddress]; exact effect _ rfl) atNext
    simpa only [setPCs, overwriteNext] using exec

inductive BranchAt : Nat → Nat → Nat → BitVec 13 → BitVec 5 → BitVec 5 → bop → Prop
  | last : BranchAt 10 4 22 12 16 13 .BEQ
  | nonzero : BranchAt 14 2 22 8 0 14 .BNE
  | sign : BranchAt 34 4 52 18 16 14 .BLTU
  | copy : BranchAt 76 2 62 (-14) 0 13 .BNE

def branchTest (test : bop) (lhs rhs : Address) : Bool :=
  match test with
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | _ => false

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i w dest : Nat}
    {imm : BitVec 13} {right left : BitVec 5} {test : bop}
    (site : BranchAt i w dest imm right left test)
    (frame : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (lhs rhs : Address)
    (readL : ∀ next, (rX_bits (r left)).run (put t .nextPC next) = .ok lhs (put t .nextPC next))
    (readR : ∀ next, (rX_bits (r right)).run (put t .nextPC next) = .ok rhs (put t .nextPC next)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if branchTest test lhs rhs then address l.actualEntry dest else address l.actualEntry (i+w))) := by
  have member : i ∈ sites := by cases site <;> decide
  have targetMember : dest ∈ sites := by cases site <;> decide
  have enc : expandedAt i = some (w, .BTYPE (imm, r right, r left, test)) := by cases site <;> rfl
  apply branchStep h frame member pc enc
  intro staged eq
  subst staged
  let next := address l.actualEntry (i+w)
  let staged := put t .nextPC next
  have hpc := inStage t next .PC _ (by decide) pc
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump staged (address l.actualEntry dest) (alignedSite h dest targetMember)
    (zca_of_frame f'.protectedFrame h.misa)
  have target : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest := by
    cases site
    · change l.actualEntry + 10#64 + 12#64 = l.actualEntry + 22#64; bv_omega
    · change l.actualEntry + 14#64 + 8#64 = l.actualEntry + 22#64; bv_omega
    · change l.actualEntry + 34#64 + 18#64 = l.actualEntry + 52#64; bv_omega
    · change l.actualEntry + 76#64 + (-14#64) = l.actualEntry + 62#64; bv_omega
  have less : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  change (execute_BTYPE imm (r right) (r left) test).run staged = _
  have rl := readL next
  have rr := readR next
  change (rX_bits (r left)).run staged = .ok lhs staged at rl
  change (rX_bits (r right)).run staged = .ok rhs staged at rr
  cases site <;>
    simp only [execute_BTYPE, run_bind, run_pure, rl, rr, branchTest, less]
  all_goals
    try simp only [Bool.not_eq_true, Bool.not_eq_false, beq_iff_eq]
    split <;> first
    | rfl
    | simp_all only [run_bind, run_read staged .PC _ hpc, Bool.not_eq_true, Bool.not_eq_false,
        beq_iff_eq, if_pos, if_neg, target, permit] <;> rfl

private theorem jumpEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, zeroWrite]

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 20)) :
    Executes [event l.actualEntry 20] t (setPCs t (address l.actualEntry 6)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 22)
  let target := address l.actualEntry 6
  have hpc := inStage t (address l.actualEntry 22) .PC _ (by decide) pc
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 20 + sign_extend (m := 64) (-14#21) = target := by
    change l.actualEntry + 20 + (-14 : Address) = l.actualEntry + 6
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 20 + sign_extend (m := 64) (-14#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 6 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 20) (address l.actualEntry 22) (-14#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f'.protectedFrame h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 20) t := run_read _ _ _ pc
  have seen : (observed (.JAL (-14, r 0))).run t = .ok (event l.actualEntry 20) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 2) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec

theorem stepJumpHeader {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 50)) :
    Executes [event l.actualEntry 50] t (setPCs t (address l.actualEntry 58)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 52)
  let target := address l.actualEntry 58
  have hpc := inStage t (address l.actualEntry 52) .PC _ (by decide) pc
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 50 + sign_extend (m := 64) (8#21) = target := by
    change l.actualEntry + 50 + (8 : Address) = l.actualEntry + 58
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 50 + sign_extend (m := 64) (8#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 58 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 50) (address l.actualEntry 52) (8#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f'.protectedFrame h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 50) t := run_read _ _ _ pc
  have seen : (observed (.JAL (8, r 0))).run t = .ok (event l.actualEntry 50) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 2) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 80)) :
    Executes [event l.actualEntry 80] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 82)
  have f' : ResidentFrame s.footprint s.machine staged :=
    resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry 82) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f'.protectedFrame h.misa)
    (landing_disabled_of_frame f'.protectedFrame h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 80) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry 80) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 2) rfl seen
    (after := put staged .nextPC (callReturn l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

theorem stepMoveCount {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ResidentFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 28))
    (n : Address) (value : t.regs.get? .x13 = some n) :
    Executes [event l.actualEntry 28] t (advance t .x15 n (address l.actualEntry 30)) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 28) t := run_read _ _ _ pc
  let staged := put t .nextPC (address l.actualEntry 30)
  have value' := inStage t (address l.actualEntry 30) .x13 n (by decide) value
  have read13 : (rX_bits (r 13)).run staged = .ok n staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ value']
  have read0 : (rX_bits (r 0)).run staged = .ok 0#64 staged := rfl
  unfold advance
  refine ordinaryStep h fr (by decide) pc (width := 2) rfl ?_ ?_ ?_
  · simp only [observed, run_bind, readPC, run_pure]
    rfl
  · rw [nextAddress]
    change (execute_RTYPE (r 13) (r 0) (r 15) .ADD).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read0, BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.DerIntPut.RISCV64
