import Expected.QuicMayElicitRVPrefix
import Proofs.QuicMayElicitRVFetch
import Proofs.QuicMayElicitRVCall
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {a : Args} {s t : RAMMachine}

private theorem unchanged (h : Frame a s) (r : Register) (v : RegisterType r)
    (ok : r = .PC ∨ r = .nextPC ∨ r = .x2 ∨ r = .x11) : Frame a (put s r v) := by
  refine ⟨?_, h.2⟩
  intro q p n sp packet
  have ne : q ≠ r := by rcases ok with rfl | rfl | rfl | rfl <;> assumption
  exact (read_put_other _ _ _ _ ne).trans (h.1 q p n sp packet)

private theorem wordRegs (s : RAMMachine) (addr v : Address) :
    (patchWord s addr v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

private theorem wordMem (p v : Address) (h : s.mem = t.mem) :
    (patchWord s p v).mem = (patchWord t p v).mem := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s t with
  | nil => exact h
  | cons i tail step =>
    simp only [List.foldl_cons]
    apply step
    simp only [patchRAM, h]

private theorem preserved (h : Frame a s) (k v : Address) (hk : k ∈ slots) :
    Frame a (patchWord s (dest a k) v) := by
  refine ⟨?_, ?_⟩
  · rw [wordRegs]; exact h.1
  · intro i outside
    exact (patchWord_outside _ _ _ _ (outside k hk)).trans (h.2 i outside)

private theorem enabled (e : PrefixEntry a) (h : Frame a s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have isa := (h.1 .misa (by decide) (by decide) (by decide) (by decide)).trans e.isa
  have user := (h.1 .cur_privilege (by decide) (by decide) (by decide) (by decide)).trans e.user
  have sup := (h.1 .senvcfg (by decide) (by decide) (by decide) (by decide)).trans e.supervisor
  have mach := (h.1 .menvcfg (by decide) (by decide) (by decide) (by decide)).trans e.machine
  exact ⟨zca_enabled s isa, landing_pads_disabled s user (user_landing_disabled s isa sup mach)⟩

private def atIndex (i : Nat) := atOffset (2 * i)

private theorem advance (e : PrefixEntry a) (h : Frame a s) (i : Nat) (hi : i < 8)
    (run : (prefixSteps i).run a.initial = .ok true s)
    (pc : s.regs.get? .PC = some (atIndex i)) (inst : instruction)
    (inside : (⟨2 * i, .compressed (halfword (2 * i)), inst⟩ : Site) ∈ sites)
    (effect : (executePrefix inst).run (put s .nextPC (atIndex (i + 1))) =
      .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some (atIndex (i + 1))) :
    (prefixSteps (i + 1)).run a.initial = .ok true (put t .PC (atIndex (i + 1))) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have compressed : isRVC (halfword (2 * i)) = true := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have even : Sail.BitVec.access (atIndex i) 0 = 0#1 := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have plus : atIndex i + 2#64 = atIndex (i + 1) := by
    unfold atIndex atOffset
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  obtain ⟨zca, landing⟩ := enabled e h
  have fetched := fetch_from_mapping _ _ _ pc even zca
    (initialFetchGranules_to_fetchGranules (e.fetches s h i (by omega)))
  rw [if_pos compressed] at fetched
  have decoded := decode_equal s _ inside zca landing
  change (decode (2 * i)).run s = .ok inst s at decoded
  rw [decode, if_pos compressed] at decoded
  rw [prefixSteps, run_bind, run]
  exact retire_compressed executePrefix _ _ _ _ pc fetched decoded (by rw [plus]; exact effect) next

-- Ordinary word store and ADDI semantics as in the timer's RV64 prologue.
private theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

private theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl


private def Progress (a : Args) (n : Nat) (mem : RAMMachine) : Prop :=
  ∃ s : RAMMachine, (prefixSteps n).run a.initial = .ok true s ∧ Frame a s ∧
    s.regs.get? .PC = some (atIndex n) ∧ s.regs.get? .x2 = some (stack a) ∧
    s.regs.get? .x11 = some a.packet ∧ s.mem = mem.mem

private theorem readStack (s : RAMMachine) (v : Address) (sp : s.regs.get? .x2 = some v) :
    (rX_bits (.Regidx 2)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x2 v sp

private theorem allocate (e : PrefixEntry a) : Progress a 1 a.initial := by
  let p := atIndex 1
  let stage := put a.initial .nextPC p
  let t := put stage .x2 (stack a)
  have start : Frame a a.initial := ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have h : Frame a stage := unchanged start _ _ (by simp)
  have done : Frame a t := unchanged h _ _ (by simp)
  have src : stage.regs.get? .x2 = some a.sp :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans e.sp
  have effect : (executePrefix (.C_ADDI16SP (-4))).run stage =
      .ok (.Retire_Success ()) t := by
    change (execute_ITYPE (-64) (.Regidx 2) (.Regidx 2) .ADDI).run stage = _
    refine add_immediate _ _ _ _ (readStack _ _ src) ?_
    change EStateM.Result.ok () (put stage .x2 (a.sp + (-64 : Address))) = .ok () t
    rw [show a.sp + (-64 : Address) = stack a by unfold stack; bv_omega]
  have run := advance e start 0 (by decide) rfl e.pc (.C_ADDI16SP (-4)) (List.getElem_mem (l := sites) (n := 0)
    (by decide)) effect ((read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨_, run, unchanged done _ _ (by simp), read_put _ _ _,
    (read_put_other _ .PC .x2 _ (by decide)).trans (read_put _ _ _), ?_, rfl⟩
  exact (read_put_other _ .PC .x11 _ (by decide)).trans
    ((read_put_other _ .x2 .x11 _ (by decide)).trans
    ((read_put_other _ .nextPC .x11 _ (by decide)).trans e.packet))

private theorem save (e : PrefixEntry a) (i : Nat) (hi : i < 8) (src : regidx)
    (u : BitVec 6) (k v : Address) (hk : k ∈ slots)
    (offset : sign_extend (m := 64) (zero_extend (m := 12) (u +++ 0#3)) = k)
    (inside : (⟨2 * i, .compressed (halfword (2 * i)), .C_SDSP (u, src)⟩ : Site) ∈ sites)
    (source : ∀ s : RAMMachine, Frame a s → s.regs.get? .x11 = some a.packet →
      (rX_bits src).run s = .ok v s)
    {mem : RAMMachine} (prior : Progress a i mem) :
    Progress a (i + 1) (patchWord mem (dest a k) v) := by
  obtain ⟨s, run, frame, pc, sp, packet, ram⟩ := prior
  let p := atIndex (i + 1)
  let stage := put s .nextPC p
  let t := patchWord stage (dest a k) v
  have h : Frame a stage := unchanged frame _ _ (by simp)
  have st : stage.regs.get? .x2 = some (stack a) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans sp
  have pk : stage.regs.get? .x11 = some a.packet :=
    (read_put_other _ .nextPC .x11 _ (by decide)).trans packet
  let imm := zero_extend (m := 12) (u +++ 0#3)
  have effect : (executePrefix (.C_SDSP (u, src))).run stage =
      .ok (.Retire_Success ()) t := by
    change (execute_STORE imm src (.Regidx 2) 8).run stage = _
    exact run_store_word src imm (e.writes stage h k hk) (e.aligned k hk) (.Regidx 2)
      (readStack _ _ st) (congrArg (stack a + ·) offset) (source stage h pk)
  have regs : t.regs = stage.regs := wordRegs _ _ _
  have next : t.regs.get? .nextPC = some p := by rw [regs]; exact read_put _ _ _
  refine ⟨_, advance e frame i hi run pc _ inside effect next,
    unchanged (preserved h k v hk) _ _ (by simp), read_put _ _ _, ?_, ?_, ?_⟩
  · rw [read_put_other _ .PC .x2 _ (by decide), regs]; exact st
  · rw [read_put_other _ .PC .x11 _ (by decide), regs]; exact pk
  · exact wordMem (s := stage) (t := mem) _ _ ram

private theorem saveAll (e : PrefixEntry a) : Progress a 7 (saved a) := by
  have step1 := allocate e
  have step2 := save e 1 (by decide) (.Regidx 1) 6 48 a.ra (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 1) (by decide)) (by
      intro s h _
      have pk := (h.1 .x1 (by decide) (by decide) (by decide) (by decide)).trans e.ra
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x1 a.ra pk)
    step1
  have step3 := save e 2 (by decide) (.Regidx 10) 0 0 a.conn (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 2) (by decide)) (by
      intro s h _
      have pk := (h.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans e.conn
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x10 a.conn pk)
    step2
  have step4 := save e 3 (by decide) (.Regidx 11) 1 8 a.packet (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 3) (by decide)) (by
      intro s _ pk
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x11 a.packet pk)
    step3
  have step5 := save e 4 (by decide) (.Regidx 12) 2 16 a.space (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 4) (by decide)) (by
      intro s h _
      have pk := (h.1 .x12 (by decide) (by decide) (by decide) (by decide)).trans e.space
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x12 a.space pk)
    step4
  have step6 := save e 5 (by decide) (.Regidx 13) 3 24 a.needs (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 5) (by decide)) (by
      intro s h _
      have pk := (h.1 .x13 (by decide) (by decide) (by decide) (by decide)).trans e.needs
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x13 a.needs pk)
    step5
  have step7 := save e 6 (by decide) (.Regidx 14) 4 32 a.out (by decide) (by decide +kernel)
    (List.getElem_mem (l := sites) (n := 6) (by decide)) (by
      intro s h _
      have pk := (h.1 .x14 (by decide) (by decide) (by decide) (by decide)).trans e.out
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x14 a.out pk)
    step6
  simp only [saved, List.foldl]
  exact step7

private theorem ready (e : PrefixEntry a) :
    ∃ c : RAMMachine, (prefixSteps 8).run a.initial = .ok true c ∧ Frame a c ∧
      c.regs.get? .PC = some RVCall.pc ∧ c.regs.get? .x2 = some (stack a) ∧
      c.regs.get? .x11 = some (stack a + 40) ∧ c.mem = (saved a).mem := by
  obtain ⟨s, run, frame, pc, sp, _, mem⟩ := saveAll e
  let p := atIndex 8
  let stage := put s .nextPC p
  let t := put stage .x11 (stack a + 40)
  have h : Frame a stage := unchanged frame _ _ (by simp)
  have done : Frame a t := unchanged h _ _ (by simp)
  have src : stage.regs.get? .x2 = some (stack a) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans sp
  have effect : (executePrefix (.C_ADDI4SPN (.Cregidx 3, 10))).run stage =
      .ok (.Retire_Success ()) t := by
    change (execute_ITYPE 40 (.Regidx 2) (.Regidx 11) .ADDI).run stage = _
    exact add_immediate _ _ _ _ (readStack _ _ src) rfl
  have finish := advance e frame 7 (by decide) run pc (.C_ADDI4SPN (.Cregidx 3, 10))
    (List.getElem_mem (l := sites) (n := 7) (by decide)) effect
    ((read_put_other _ .x11 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨_, finish, unchanged done _ _ (by simp), read_put _ _ _, ?_,
    (read_put_other _ .PC .x11 _ (by decide)).trans (read_put _ _ _), mem⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans
    ((read_put_other _ .x11 .x2 _ (by decide)).trans src)

theorem fetched_prefix : PrefixExpected := by
  intro a e
  obtain ⟨c, run, frame, pc, sp, slot, mem⟩ := ready e
  have word := (e.fetches c frame 8 (by decide)).word (by decide +kernel)
  have grant : RVCall.Entry a.mapping c := by
    refine ⟨pc, ?_, ?_, ?_, ?_, ?_, word.1, word.2⟩
    · exact (frame.1 _ (by decide) (by decide) (by decide) (by decide)).trans e.isa
    · exact (frame.1 _ (by decide) (by decide) (by decide) (by decide)).trans e.user
    · exact (frame.1 _ (by decide) (by decide) (by decide) (by decide)).trans e.supervisor
    · exact (frame.1 _ (by decide) (by decide) (by decide) (by decide)).trans e.machine
    · intro i
      have eq : RVCall.pc + BitVec.ofNat 64 i.val = atOffset (16 + i.val) := by
        unfold atOffset
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      rw [eq]
      exact e.executable ⟨16 + i.val, by omega⟩
  obtain ⟨call, destPC, ra, unchangedMem⟩ := RVCall.fetched_call a.mapping c grant
  have conn := (frame.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans e.conn
  refine ⟨c, _, run, grant, call, destPC, ra, ?_, ?_, ?_, unchangedMem.trans mem, frame⟩
  all_goals
    unfold RVCall.afterCall
    simp (disch := decide) only [read_put_other] <;> assumption

end Quic.MayElicit.RVImage
