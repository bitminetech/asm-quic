import Proofs.QuicRxLimitsRISCV64Fetch
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


def setPCs (s : RAMMachine) (pc : Address) : RAMMachine :=
  put (put s .nextPC pc) .PC pc

def advance (s : RAMMachine) (reg : Register) (w : RegisterType reg) (pc : Address) : RAMMachine :=
  put (put (put s .nextPC pc) reg w) .PC pc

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
    (seen : (observed (if pc.toNat % 4 = 0 then 4 else width) ins).run s = .ok access s)
    (effect : (scalar ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    fetchedStep.run s = .ok (some access) (put t .PC next) := by
  have get : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
  simp only [fetchedStep, run_bind, decoded, get, seen, retire_decoded scalar width ins pc next atPC effect atNext,
    ↓reduceIte, run_pure]

theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ sites) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have e : offset % 2 = 0 := (fetch_extent offset inside).1
  have k := h.entryAligned
  simp [address, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) {offset : Nat}
    (inside : offset ∈ sites) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (expandedAt offset) t := by
  have grant := h.fetch offset inside
  have transport := fetchGranules_of_frame h.stableRead frame (address l.actualEntry offset)
    (halfword offset) (halfword (offset + 2))
    (Or.inl ⟨rfl, Or.inl ⟨offset, inside, rfl, Or.inr rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inl ⟨offset, inside, rfl, Or.inl rfl⟩⟩)
    (Or.inl ⟨rfl, Or.inr ⟨offset, inside, rfl, rfl⟩⟩)
    ⟨grant.word, grant.low, grant.upper⟩
  exact fetch_decode _ t _ offset inside atPC (alignedSite h offset inside) (zca_of_frame frame h.misa)
    (landing_disabled_of_frame frame h.misa h.supervisor h.machineConfig h.mode)
    ⟨transport.word, transport.low, transport.upper⟩

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s reg value pc) :=
  frame_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ProtectedFrame footprint s (setPCs s pc) :=
  frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_put footprint _ .PC pc (by simp [ScratchRegister]))

private theorem readFromFrame {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) {a}
    (inside : Scope l s a 8 (.Load .Data)) (initial : ReadGrant s.mapping s.machine a) :
    ReadGrant s.mapping t a :=
  ⟨h.stableRead.transformLoad s.machine t a frame.1 initial.unmasked,
   h.stableRead.transport s.machine t a 8 _ frame.1 frame.2 inside initial.granted⟩

private theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.translationMode
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.mode),
    ⟨mode, h.stableRead.userMode s.machine t mode frame.1 atMode⟩⟩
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
    {i width : Nat} {ins : instruction} {next : Address} {event : Access}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, ins))
    (observation : (observed (if (address l.actualEntry i).toNat % 4 = 0 then 4 else width) ins).run t = .ok event t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some event) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem executeWord (s : RAMMachine) (data : BitVec 64)
    (off : BitVec 12) (src dst : BitVec 5) (reg : Register) (convert : RegisterType reg = Address)
    (read : (vmem_read (r src) (sign_extend (m := 64) off) 8 (.Load .Data) false false false).run s = .ok (.Ok data) s)
    (result : (wX_bits (r dst) data).run s = .ok () (put s reg (convert.symm ▸ data))) :
    (execute_LOAD off (r src) (r dst) false 8).run s =
      .ok (.Retire_Success ()) (put s reg (convert.symm ▸ data)) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word, run_bind, result]
  rfl

private theorem execute_store64 (s t : RAMMachine) (source dest : regidx) (off : BitVec 12) (data : BitVec 64)
    (read : (rX_bits source).run s = .ok data s)
    (write : (vmem_write dest (sign_extend (m := 64) off) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE off source dest 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

def fetchWidth (pc : Address) (width : Nat) : Nat :=
  if pc.toNat % 4 = 0 then 4 else width

theorem stepLoad {l s} (h : Loaded l s) {t : RAMMachine}
    {i width : Nat} {src dst : BitVec 5} {off : BitVec 12}
    (reg : Register) (convert : RegisterType reg = Address)
    (f : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, .LOAD (off, r src, r dst, false, 8)))
    (pointer a : Address) ( effective : pointer + sign_extend (m := 64) off = a)
    (scope : a ∈ readAddresses s.buffers) (aligned : a.toNat % 8 = 0)
    (ptr : (rX_bits (r src)).run t = .ok pointer t)
    (stagedPtr : let staged := put t .nextPC (address l.actualEntry (i+width))
      (rX_bits (r src)).run staged = .ok pointer staged)
    (result : ∀ m v, (wX_bits (r dst) v).run m = .ok () (put m reg (convert.symm ▸ v)))
    (notNext : reg ≠ .nextPC) :
    Executes [⟨address l.actualEntry i, fetchWidth (address l.actualEntry i) width, some (a,8), none⟩] t
      (advance t reg (convert.symm ▸ mappedBytes s.mapping a 8) (address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have frame : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := readFromFrame h frame (Or.inr ⟨rfl, scope, rfl⟩) (h.dataRead a scope)
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h frame
  have v := registerWordRead (r src) (off := sign_extend (m := 64) off) stagedPtr
    (by simpa only [effective] using grant.unmasked) m mode hm mp user hmode
    (by simpa only [effective] using grant.granted) (by simpa only [effective] using aligned)
  rw [effective] at v
  have atPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  refine .next pc (ordinaryStep h f site pc encoding ?_ ?_ ?_) (.stop _)
  · simp only [observed, run_bind, atPC, ptr, run_pure, effective, fetchWidth]
    rfl
  · rw [nextAddress]
    exact executeWord staged _ off src dst reg convert v (result _ _)
  · exact (read_put_other _ _ _ _ (Ne.symm notNext)).trans (read_put _ _ _)

theorem stepStore {l s} (h : Loaded l s) {t : RAMMachine}
    {i width : Nat} {src dst : BitVec 5} {off : BitVec 12}
    (f : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, .STORE (off, r src, r dst, 8)))
    (pointer a data : Address) (effective : pointer + sign_extend (m := 64) off = a)
    (scope : a ∈ writeAddresses s.buffers) (aligned : a.toNat % 8 = 0)
    (ptr : (rX_bits (r dst)).run t = .ok pointer t)
    (stagedPtr : let staged := put t .nextPC (address l.actualEntry (i+width))
      (rX_bits (r dst)).run staged = .ok pointer staged)
    (stagedData : let staged := put t .nextPC (address l.actualEntry (i+width))
      (rX_bits (r src)).run staged = .ok data staged) :
    Executes [⟨address l.actualEntry i, fetchWidth (address l.actualEntry i) width, none, some (a,8)⟩] t
      (put (patchWord (put t .nextPC (address l.actualEntry (i+width))) (s.physicalAt a) data)
        .PC (address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have frame : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have grant := h.stableWrite.transport _ _ _ _ frame (h.dataWrite a scope)
  have unm := grant.unmasked
  have writes := virtualWordWrite grant aligned data
  have pointerRead : (rX_bits (r dst)).run staged = .ok pointer staged := stagedPtr
  have store : (vmem_write (r dst) (sign_extend (m := 64) off) 8 data
      (.Store .Data) false false false).run staged =
        .ok (.Ok true) (patchWord staged (s.physicalAt a) data) := by
    simp only [EStateM.run] at pointerRead unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointerRead,
      effective, unm, writes, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have atPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  refine .next pc (ordinaryStep h f site pc encoding ?_ ?_ ?_) (.stop _)
  · simp only [observed, run_bind, atPC, ptr, run_pure, effective, fetchWidth]
    rfl
  · rw [nextAddress]
    exact execute_store64 staged _ (r src) (r dst) off data stagedData store
  · exact read_put _ _ _

end Quic.RxLimits.RISCV64
