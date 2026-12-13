import Expected.QuicDerDigitsRISCV64Baseline
import Proofs.QuicDerDigitsRISCV64Decode
import Proofs.QuicDerDigitsBaseline
import Proofs.RISCV64WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerDigits.RISCV64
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
    ((frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa)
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
    (frame : ProtectedFrame s.footprint s.machine t) {a w}
    (inside : Scope l s a w (.Load .Data)) (initial : ReadGrant s s.machine a w) :
    ReadGrant s t a w :=
  ⟨h.stableRead.transformLoad s.machine t a frame.1 initial.unmasked,
   h.stableRead.transport s.machine t a w _ frame.1 frame.2 inside initial.granted⟩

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
private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem executeCount (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 11) false 8).run s =
      .ok (.Retire_Success ()) (put s .x11 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (source : s.regs.get? .x13 = some data) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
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



private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Address) :
    mult_to_bits_half .Signed .Signed v (10 : Address) .Low = v * 10 := by
  change ((BitVec.ofInt 129 (v.toInt * (10 : Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]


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
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ sites)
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
  | zero : AddAt 2 2 0 0 13 .x13
  | radix : AddAt 4 2 10 0 15 .x15
  | limit : AddAt 6 2 9 0 16 .x16
  | subtract : AddAt 14 4 (-48) 14 14 .x14
  | pointer : AddAt 28 2 1 10 10 .x10
  | count : AddAt 30 2 (-1) 11 11 .x11
  | fail : AddAt 34 2 (-1) 0 13 .x13
  | status : AddAt 38 2 0 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i w imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ProtectedFrame s.footprint s.machine t)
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

theorem stepMul {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 22))
    (value : Address) (at13 : t.regs.get? .x13 = some value) (at15 : t.regs.get? .x15 = some 10) :
    Executes [event l.actualEntry 22] t (advance t .x13 (value * 10) (address l.actualEntry 26)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 26)
  have read13 : (rX_bits (r 13)).run staged = .ok value staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x13 _ (inStage _ _ _ _ (by decide) at13)]
  have read15 : (rX_bits (r 15)).run staged = .ok 10 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x15 _ (inStage _ _ _ _ (by decide) at15)]
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 22) t := run_read _ _ _ pc
  refine ordinaryStep h fr (by decide) pc (width := 4)
    (ins := .MUL (r 15, r 13, r 13, ⟨.Low, .Signed, .Signed⟩)) rfl
    (by simp only [observed, run_bind, readPC, run_pure]; rfl) ?_
    ((read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _))
  rw [nextAddress]
  change (execute_MUL (r 15) (r 13) (r 13) _).run staged = _
  simp only [execute_MUL, run_bind, read13, read15, mul_op.signed_rs1, mul_op.signed_rs2,
    mul_op.result_part, run_pure]
  erw [lowMul]
  rfl

theorem stepAccumulate {l s} (h : Loaded l s) {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 26))
    (a b : Address) (at13 : t.regs.get? .x13 = some a) (at14 : t.regs.get? .x14 = some b) :
    Executes [event l.actualEntry 26] t (advance t .x13 (a + b) (address l.actualEntry 28)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 28)
  have read13 : (rX_bits (r 13)).run staged = .ok a staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x13 _ (inStage _ _ _ _ (by decide) at13)]
  have read14 : (rX_bits (r 14)).run staged = .ok b staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x14 _ (inStage _ _ _ _ (by decide) at14)]
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 26) t := run_read _ _ _ pc
  refine ordinaryStep h fr (by decide) pc (width := 2)
    (ins := .RTYPE (r 14, r 13, r 13, .ADD)) rfl
    (by simp only [observed, run_bind, readPC, run_pure]; rfl) ?_
    ((read_put_other _ .x13 .nextPC _ (by decide)).trans (read_put _ _ _))
  rw [nextAddress]
  change (execute_RTYPE (r 14) (r 13) (r 13) .ADD).run staged = _
  simp only [execute_RTYPE, run_bind, read13, read14, run_pure]
  rfl

theorem stepCount {l s} (h : Loaded l s) :
    Executes [readAt l.actualEntry 0 s.countPointer 8] s.machine
      (advance s.machine .x11 (mappedBytes s.mapping s.countPointer 8) (address l.actualEntry 2)) := by
  have pc : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by simpa [address] using h.atPC
  let t := s.machine
  let staged := put t .nextPC (address l.actualEntry 2)
  have f := frame_refl s.footprint t
  have f' : ProtectedFrame s.footprint t staged :=
    frame_put _ _ _ _ (by simp [ScratchRegister])
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) h.countRead
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 11)).run staged = .ok s.countPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x11 _ (inStage t _ _ _ (by decide) h.atCount)]
  have value := registerWordRead (r 11) (off := 0) src
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (by simpa [key] using h.geometry.countAligned)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 0) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 11)).run t = .ok s.countPointer t := by
    simp [t, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h.atCount]
  have observation : (observed (.LOAD (0, r 11, r 11, false, 8))).run t =
      .ok (readAt l.actualEntry 0 s.countPointer 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 0) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact executeCount staged _ (by simpa using value)
  · exact (read_put_other _ .x11 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepByte {l s} (h : Loaded l s) {t : RAMMachine} {j : Nat} (inSpan : j < s.count)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 10))
    (ptr : t.regs.get? .x10 = some (address s.span j)) :
    Executes [readAt l.actualEntry 10 (address s.span j) 1] t
      (advance t .x14 ((s.mapping.byteAt (address s.span j)).zeroExtend 64) (address l.actualEntry 14)) := by
  let staged := put t .nextPC (address l.actualEntry 14)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have inputGrant : ReadGrant s s.machine (address s.span j) 1 := by
    obtain ⟨accessible, fits, _, _, read⟩ := h.spanBorrow
    have inside : j < (key l s).bytes.length := by
      change j < (slice s.mapping.byteAt s.span s.count).length
      simpa [bytesLength] using inSpan
    exact read j (Nat.lt_of_lt_of_le inside fits)
  have grant := readFromFrame h f' (Or.inr ⟨rfl, Or.inr ⟨j, inSpan, rfl, rfl⟩⟩) inputGrant
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h f'
  have src : (rX_bits (r 10)).run staged = .ok (address s.span j) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 _ (inStage t _ _ _ (by decide) ptr)]
  have value := registerWidth1Read (r 10) (off := 0) src
    (by simpa using grant.unmasked) m mode hm mp user hmode (by simpa using grant.granted)
    (Nat.mod_one _)
  have rd : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run staged =
      .ok (.Ok (s.mapping.byteAt (address s.span j))) staged := by
    simpa [mappedBytes] using value
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 10) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 10)).run t = .ok (address s.span j) t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ ptr]
  have observation : (observed (.LOAD (0, r 10, r 14, true, 1))).run t =
      .ok (readAt l.actualEntry 10 (address s.span j) 1) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [readAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 10) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD 0 (r 10) (r 14) true 1).run staged = _
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [rd]
    rfl
  · exact (read_put_other _ .x14 .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepStore {l s} (h : Loaded l s) {t : RAMMachine} (v : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 36))
    (ptr : t.regs.get? .x12 = some s.output) (data : t.regs.get? .x13 = some v) :
    Executes [writeAt l.actualEntry 36 s.output 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry 38)) (s.physicalAt s.output) v)
        .PC (address l.actualEntry 38)) := by
  let staged := put t .nextPC (address l.actualEntry 38)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 36) t := run_read _ _ _ pc
  have pointer : (rX_bits (r 12)).run t = .ok s.output t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ ptr]
  have observation : (observed (.STORE (0, r 13, r 12, 8))).run t =
      .ok (writeAt l.actualEntry 36 s.output 8) t := by
    simp only [observed, run_bind, readPC, pointer, run_pure]
    simp [writeAt, event, show sign_extend (m := 64) (0#12) = 0 by decide]
  have decoded := decodedSite h f (offset := 36) (by decide) pc
  refine .next pc (stepFinish pc decoded observation ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact store64_mapped staged _ _ v (h.stableWrite.transport _ _ _ _ f' h.store)
      h.geometry.outputAligned (inStage t _ _ _ (by decide) ptr)
      (inStage t _ _ _ (by decide) data)
  · exact read_put _ _ _

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i w : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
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

theorem stepCheckCount {l s} (h : Loaded l s) {t : RAMMachine} (n : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 8))
    (src : t.regs.get? .x11 = some n) :
    Executes [event l.actualEntry 8] t
      (setPCs t (if n == 0 then address l.actualEntry 36 else address l.actualEntry 10)) := by
  apply branchStep h f (w := 2) (by decide) pc rfl (address l.actualEntry 36) (n == 0)
  intro staged eq
  subst staged
  let t' := put t .nextPC (address l.actualEntry 10)
  have at11 := inStage t (address l.actualEntry 10) _ _ (by decide) src
  have rx : (rX_bits (r 11)).run t' = .ok n t' := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t' .x11 n at11]
  have rzero : (rX_bits (r 0)).run t' = .ok 0 t' := rfl
  have hpc := inStage t (address l.actualEntry 10) _ _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine t' := frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump t' (address l.actualEntry 36) (alignedSite h 36 (by decide)) (zca_of_frame f' h.misa)
  change (execute_BTYPE 28 (r 0) (r 11) .BEQ).run t' =
    .ok (.Retire_Success ()) (if n == 0 then put t' .nextPC (address l.actualEntry 36) else t')
  simp only [execute_BTYPE, run_bind, rx, rzero, run_pure]
  split
  · simp only [run_bind, run_read t' .PC _ hpc]
    change (jump_to (address l.actualEntry 8 + 28)).run t' = _
    rw [show address l.actualEntry 8 + (28 : Address) = address l.actualEntry 36 from nextAddress _ 8 28]
    exact permit
  · rfl

theorem stepCheckDigit {l s} (h : Loaded l s) {t : RAMMachine} (digit : Address)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 18))
    (src : t.regs.get? .x14 = some digit) (limit : t.regs.get? .x16 = some 9) :
    Executes [event l.actualEntry 18] t
      (setPCs t (if decide (9 < digit.toNat) then address l.actualEntry 34 else address l.actualEntry 22)) := by
  apply branchStep h f (w := 4) (by decide) pc rfl (address l.actualEntry 34) (decide (9 < digit.toNat))
  intro staged eq
  subst staged
  let t' := put t .nextPC (address l.actualEntry 22)
  have at14 := inStage t (address l.actualEntry 22) _ _ (by decide) src
  have at16 := inStage t (address l.actualEntry 22) _ _ (by decide) limit
  have rd : (rX_bits (r 14)).run t' = .ok digit t' := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t' .x14 digit at14]
  have rl : (rX_bits (r 16)).run t' = .ok 9 t' := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t' .x16 9 at16]
  have hpc := inStage t (address l.actualEntry 22) _ _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine t' := frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump t' (address l.actualEntry 34) (alignedSite h 34 (by decide)) (zca_of_frame f' h.misa)
  have condition : zopz0zI_u (9 : Address) digit = decide (9 < digit.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
    omega
  change (execute_BTYPE 16 (r 14) (r 16) .BLTU).run t' =
    .ok (.Retire_Success ()) (if decide (9 < digit.toNat) then put t' .nextPC (address l.actualEntry 34) else t')
  simp only [execute_BTYPE, run_bind, rd, rl, run_pure, condition]
  split
  · simp only [run_bind, run_read t' .PC _ hpc]
    change (jump_to (address l.actualEntry 18 + 16)).run t' = _
    rw [show address l.actualEntry 18 + (16 : Address) = address l.actualEntry 34 from nextAddress _ 18 16]
    exact permit
  · rfl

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
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 32)) :
    Executes [event l.actualEntry 32] t (setPCs t (address l.actualEntry 8)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 34)
  let target := address l.actualEntry 8
  have hpc := inStage t (address l.actualEntry 34) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have targetEq : address l.actualEntry 32 + sign_extend (m := 64) (-24#21) = target := by
    change l.actualEntry + 32 + (-24 : Address) = l.actualEntry + 8
    bv_omega
  have aligned : Sail.BitVec.access (address l.actualEntry 32 + sign_extend (m := 64) (-24#21)) 0 = 0#1 := by
    rw [targetEq]
    exact alignedSite h 8 (by decide)
  have effect := jumpEffect staged (address l.actualEntry 32) (address l.actualEntry 34) (-24#21)
    hpc (read_put _ _ _) aligned (zca_of_frame f' h.misa)
  rw [targetEq] at effect
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 32) t := run_read _ _ _ pc
  have seen : (observed (.JAL (-24, r 0))).run t = .ok (event l.actualEntry 32) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 2) rfl seen
    (after := put staged .nextPC target)
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, target, setPCs, overwriteNext] using exec

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 40)) :
    Executes [event l.actualEntry 40] t (setPCs t (callReturn l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry 42)
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (callReturn l) (address l.actualEntry 42) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry 40) t := run_read _ _ _ pc
  have seen : (observed (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry 40) t := by
    simp only [observed, run_bind, readPC, run_pure]
    rfl
  have exec := ordinaryStep h f (by decide) pc (width := 2) rfl seen
    (after := put staged .nextPC (callReturn l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

end Quic.DerDigits.RISCV64
