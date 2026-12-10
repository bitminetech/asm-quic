import Requirements.QuicVputRISCV64
import Proofs.QuicVputRISCV64Decode
import Proofs.RISCV64WordRAM
import Proofs.QuicVputReference

noncomputable section
namespace Quic.Vput.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false

theorem fetch_at (c : EntryContext) (entry : Entry c) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s)
    (offset : Nat) (site : offset ∈ sites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 offset)) :
    let half := halfword offset
    let high := if offset = 80 then c.upper else halfword (offset + 2)
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  have even : offset % 2 = 0 := by
    have all : ∀ i ∈ sites, i % 2 = 0 := by decide +kernel
    exact all offset site
  have aligned : Sail.BitVec.access (c.base + BitVec.ofNat 64 offset) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, entry.baseAligned,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]
  exact fetch_from_initial_frame entry.platform frame _ _ _ (entry.codeScope _ _)
    (entry.codeScope _ _) (entry.codeScope _ _) (entry.fetchAt offset site) entry.misa pc aligned

theorem retiredPrefix (n : Nat) (s t : RAMMachine) (trace : List Observation)
    (h : ((do
      match ← fetch () with
      | .F_RVC word => step 2 (← encdec_compressed_backwards word)
      | .F_Base word => step 4 (← encdec_backwards word)
      | _ => pure none) : SailM (Option (List Observation))).run s = .ok (some trace) t) :
    (run (n + 1)).run s = ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
      SailM (Option (List Observation))).run t := by
  rw [run, run_bind]
  simp only [run_bind] at h
  cases fetched : (fetch ()).run s with
  | error => rw [fetched] at h; contradiction
  | ok f m =>
    simp only [fetched] at h
    cases f <;> simp only [run_bind, run_pure] at h ⊢
    case F_RVC word =>
      cases decoded : (encdec_compressed_backwards word).run m with
      | error => simp [decoded] at h
      | ok inst state =>
        simp only [decoded] at h ⊢
        rw [h]
        change ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
          SailM (Option (List Observation))).run t = _
        simp only [run_bind, run_pure]
    case F_Base word =>
      cases decoded : (encdec_backwards word).run m with
      | error => simp [decoded] at h
      | ok inst state =>
        simp only [decoded] at h ⊢
        rw [h]
        change ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
          SailM (Option (List Observation))).run t = _
        simp only [run_bind, run_pure]
    all_goals simp_all

theorem runAt (c : EntryContext) (entry : Entry c) (s t : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s)
    (i n width : Nat) (site : i ∈ sites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 i))
    (inst : instruction) (table : expandedAt i = some (width, inst))
    (trace : List Observation) (observed : (observe inst).run s = .ok trace s)
    (retired : (retireDecoded executeSite width inst).run s = .ok true t) :
    (run (n + 1)).run s = ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
      SailM (Option (List Observation))).run t := by
  apply retiredPrefix
  have fetchResult := fetch_at c entry s frame i site pc
  have decoded := decode_image i site s (zca_of_frame frame entry.misa)
    (landing_disabled_of_frame frame entry.misa entry.supervisor entry.machine entry.privilege)
  rw [table, run_map] at decoded
  have plain : (decodeAt i).run s = .ok (width, inst) s := by
    cases hd : (decodeAt i).run s <;> simp_all
  have same (d : SailM instruction) (bytes' : Nat)
      (go : ((fun next => (bytes', expand next)) <$> d : SailM (Nat × instruction)).run s =
        .ok (width, inst) s) :
      ((d >>= step bytes') : SailM (Option (List Observation))).run s = .ok (some trace) t := by
    rw [run_map] at go
    rw [run_bind]
    cases dec : d.run s with
    | error => simp [dec] at go
    | ok next st =>
      simp only [dec, EStateM.Result.ok.injEq, Prod.mk.injEq] at go
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := go
      simp only [step, run_bind, observed, retired, if_true, run_pure]
  simp only [run_bind, fetchResult]
  by_cases compressed : isRVC (halfword i) = true
  · simp only [compressed, if_true]
    have go : (((fun next => (2, expand next)) <$> encdec_compressed_backwards (halfword i)) :
        SailM (Nat × instruction)).run s = .ok (width, inst) s := by
      simpa only [decodeAt, compressed, if_true, run_map, run_bind, run_pure] using plain
    exact same _ 2 go
  · have last : i ≠ 80 := by
      intro h
      subst i
      exact compressed (by decide)
    simp only [compressed, last, if_false]
    have go : (((fun next => (4, expand next)) <$>
        encdec_backwards (halfword (i + 2) ++ halfword i)) :
        SailM (Nat × instruction)).run s = .ok (width, inst) s := by
      simpa only [decodeAt, compressed, Bool.false_eq_true, if_false, run_map, run_bind, run_pure] using plain
    exact same _ 4 go

private abbrev reg : BitVec 5 → regidx := .Regidx
private abbrev addr (c : EntryContext) (i : Nat) : Address := c.base + BitVec.ofNat 64 i

private def Ready (c : EntryContext) (s : RAMMachine) (i : Nat) : Prop :=
  ProtectedFrame c.footprint c.initial s ∧ s.regs.get? .PC = some (addr c i)

private def Prefix (s t : RAMMachine) (count : Nat) (trace : List Observation) : Prop :=
  ∀ n, (run (n + count)).run s = ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
    SailM (Option (List Observation))).run t

private theorem purePrefix (s : RAMMachine) : Prefix s s 0 [] := by
  intro n
  simp only [Nat.add_zero, run_bind, run_pure, List.nil_append]
  cases (run n).run s with
  | error => rfl
  | ok v st => cases v <;> rfl

private theorem prefixTrans {s t u : RAMMachine} {a b : Nat} {xs ys : List Observation}
    (first : Prefix s t a xs) (second : Prefix t u b ys) :
    Prefix s u (b + a) (xs ++ ys) := by
  intro n
  rw [← Nat.add_assoc, first (n + b)]
  simp only [run_bind, run_pure]
  rw [second n]
  simp only [run_bind, run_pure]
  cases (run n).run u with
  | error => rfl
  | ok v st => cases v <;> simp [List.append_assoc]

private theorem stepEffect (c : EntryContext) (e : Entry c) (s after : RAMMachine)
    (i width : Nat) (ready : Ready c s i)
    (site : i ∈ sites) (inst : instruction) (table : expandedAt i = some (width, inst))
    (trace : List Observation) (observed : (observe inst).run s = .ok trace s)
    (effect : (executeSite inst).run (put s .nextPC (addr c i + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (next : Address) (atNext : after.regs.get? .nextPC = some next) :
    Prefix s (put after .PC next) 1 trace := by
  intro n
  exact runAt c e s _ ready.1 i n width site ready.2 inst table trace observed
    (retire_decoded executeSite width inst _ next ready.2 effect atNext)

private theorem readPC (s : RAMMachine) (pc : Address) (h : s.regs.get? .PC = some pc) :
    (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc h

private def writeThen (s : RAMMachine) (pc : Address) (r : Register)
    (v : RegisterType r) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

private theorem plusOffset (c : EntryContext) (i w : Nat) :
    addr c i + BitVec.ofNat 64 w = addr c (i + w) := by
  simp [BitVec.ofNat_add, BitVec.add_assoc]

private theorem putReady {c : EntryContext} {s : RAMMachine} {i : Nat}
    (f : ProtectedFrame c.footprint c.initial s) (r : Register) (v : RegisterType r)
    (rs : ScratchRegister r) :
    Ready c (writeThen s (addr c i) r v) i := by
  refine ⟨frame_trans f (frame_three_registers _ _ .nextPC _ ?_ r v rs .PC _ ?_), read_put _ _ _⟩ <;>
    simp [ScratchRegister]

private theorem writeStep {c : EntryContext} (e : Entry c) {s : RAMMachine}
    (i w : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (inst : instruction) (table : expandedAt i = some (w, inst))
    (r : Register) (v : RegisterType r) (rs : ScratchRegister r) (rn : r ≠ .nextPC)
    (trace : List Observation) (observed : (observe inst).run s = .ok trace s)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) r v)) :
    Prefix s (writeThen s (addr c (i + w)) r v) 1 trace ∧
      Ready c (writeThen s (addr c (i + w)) r v) (i + w) := by
  refine ⟨?_, putReady ready.1 r v rs⟩
  refine stepEffect c e s _ i w ready site inst table trace observed ?_ _ ?_
  · rwa [plusOffset]
  · rw [read_put_other _ _ _ _ (Ne.symm rn), read_put]

private theorem mappedLoad (c : EntryContext) (e : Entry c) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s) (src : regidx) (address : Address)
    (source : (rX_bits src).run s = .ok address s)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run c.initial =
      .ok (.Virtaddr address) c.initial)
    (scopeGrant : c.scope address 8 (.Load .Data))
    (ram : OrdinaryRead c.mapping c.initial address 8 (.Load .Data))
    (aligned : address.toNat % 8 = 0) :
    (vmem_read src 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping address 8)) s := by
  have transport := e.platform.transport c.initial s address 8 (.Load .Data) frame.1 frame.2 scopeGrant ram
  have mode := e.platform.userMode c.initial s c.mode frame.1 e.modeGrant
  have transformed := e.platform.transformLoad c.initial s address frame.1 unmasked
  have stat : s.regs.get? .mstatus = some c.status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans e.statusReg
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have read := registerWordRead src source (off := 0) (by simpa using transformed) c.status c.mode
    stat e.mp user mode (by simpa using transport) (by simpa using aligned)
  simpa using read

private theorem executeLoad (s : RAMMachine) (src dst : regidx) (data : Address)
    (grant : (vmem_read src 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 src dst false 8).run s =
      ((wX_bits dst data >>= fun _ => pure (.Retire_Success ())) : SailM ExecutionResult).run s := by
  have assertWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, assertWidth, imm]
  erw [grant]
  simp only [run_bind]
  erw [show extend_value false data = data from BitVec.signExtend_eq data]
  rfl

private theorem inputStep (c : EntryContext) (e : Entry c) :
    let s := writeThen c.initial (addr c 2) .x13 (value c)
    Prefix c.initial s 1 [.fetch c.base, .read c.input 8] ∧ Ready c s 2 := by
  have rd : (rX_bits (reg 10)).run c.initial = .ok c.input c.initial := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ e.inputReg]
  have obs : (observe (.LOAD (0, reg 10, reg 13, false, 8))).run c.initial =
      .ok [.fetch c.base, .read c.input 8] c.initial := by
    simp only [observe, run_bind, run_map, run_pure, readPC _ _ e.pc]
    rw [rd]
    simp [show sign_extend (m := 64) (0#12) = 0#64 by rfl]
  let s := put c.initial .nextPC (addr c 2)
  have f := frame_put c.footprint c.initial .nextPC (addr c 2) (by simp [ScratchRegister])
  have readInput : s.regs.get? .x10 = some c.input := by
    rw [show s = _ from rfl, read_put_other _ _ _ _ (by decide), e.inputReg]
  have rx : (rX_bits (reg 10)).run s = .ok c.input s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ readInput]
  have grant := mappedLoad c e s f (reg 10) c.input rx e.unmaskedInput e.inputScope e.readInput e.inputAligned
  have effect := executeLoad s (reg 10) (reg 13) (value c) grant
  have staged : (executeSite (.LOAD (0, reg 10, reg 13, false, 8))).run s =
      .ok (.Retire_Success ()) (put s .x13 (value c)) := effect
  exact writeStep e 0 2 ⟨frame_refl _ _, by simpa using e.pc⟩ (by decide) _ rfl .x13 _ (by simp [ScratchRegister])
    (by decide) _ obs staged

private theorem alignedSite (c : EntryContext) (e : Entry c) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (addr c i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, e.baseAligned,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]

private def setPC (s : RAMMachine) (fall target : Address) : RAMMachine :=
  put (put (put s .nextPC fall) .nextPC target) .PC target

private theorem setPCReady {c : EntryContext} {s : RAMMachine} {i fall : Nat}
    (f : ProtectedFrame c.footprint c.initial s) :
    Ready c (setPC s (addr c fall) (addr c i)) i :=
  ⟨frame_trans f (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister])
    .nextPC _ (by simp [ScratchRegister]) .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

private def branchTaken (op : bop) (a b : Address) : Bool :=
  match op with
  | .BLTU => decide (a.toNat < b.toNat)
  | .BNE => !(a == b)
  | _ => false

private theorem branchStep {c : EntryContext} (e : Entry c) {s : RAMMachine}
    (i w target : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (imm : BitVec 13) (op : bop) (rhs lhs : regidx)
    (table : expandedAt i = some (w, .BTYPE (imm, rhs, lhs, op)))
    (supported : op = .BLTU ∨ op = .BNE)
    (targetPC : addr c i + sign_extend (m := 64) imm = addr c target)
    (targetEven : target % 2 = 0)
    (a b : Address)
    (readA : (rX_bits lhs).run (put s .nextPC (addr c (i + w))) =
      .ok a (put s .nextPC (addr c (i + w))))
    (readB : (rX_bits rhs).run (put s .nextPC (addr c (i + w))) =
      .ok b (put s .nextPC (addr c (i + w)))) :
    let taken := branchTaken op a b
    let j := if taken then target else i + w
    let t := if taken then setPC s (addr c (i + w)) (addr c target)
      else put (put s .nextPC (addr c (i + w))) .PC (addr c (i + w))
    Prefix s t 1 [.fetch (addr c i)] ∧ Ready c t j := by
  let p := put s .nextPC (addr c (i + w))
  have f := frame_trans ready.1 (frame_put c.footprint s .nextPC (addr c (i + w)) (by simp [ScratchRegister]))
  have pc : p.regs.get? .PC = some (addr c i) := by
    exact (read_put_other s .nextPC .PC _ (by decide)).trans ready.2
  have yes : (jump_to (addr c target)).run p =
      .ok (.Retire_Success ()) (put p .nextPC (addr c target)) :=
    permit_jump p _ (alignedSite c e target targetEven) (zca_of_frame f e.misa)
  have ob : (observe (.BTYPE (imm, rhs, lhs, op))).run s =
      .ok [.fetch (addr c i)] s := by
    simp [observe, run_map, readPC _ _ ready.2]
  have execClass (taken : Bool) :
      (executeSite (.BTYPE (imm, rhs, lhs, op))).run p =
        .ok (.Retire_Success ()) (if taken then put p .nextPC (addr c target) else p) →
      let j := if taken then target else i + w
      let t := if taken then setPC s (addr c (i + w)) (addr c target) else put p .PC (addr c (i + w))
      Prefix s t 1 [.fetch (addr c i)] ∧ Ready c t j := by
    intro execution
    cases taken
    · exact ⟨stepEffect c e s p i w ready site _ table _ ob
        (by rw [plusOffset]; exact execution) _ (read_put _ _ _),
        ⟨frame_trans f (frame_put _ _ .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩⟩
    · exact ⟨stepEffect c e s (put p .nextPC (addr c target)) i w ready site _ table _ ob
        (by rw [plusOffset]; exact execution) _ (read_put _ _ _), setPCReady ready.1⟩
  apply execClass
  change (rX_bits lhs).run p = .ok a p at readA
  change (rX_bits rhs).run p = .ok b p at readB
  rcases supported with rfl|rfl
  · simp only [executeSite, execute_BTYPE, run_bind, readA, readB, run_pure, branchTaken]
    have cmp : zopz0zI_u a b = decide (a.toNat < b.toNat) := by simp [zopz0zI_u, Sail.BitVec.toNatInt]
    rw [cmp]
    by_cases h : a.toNat < b.toNat
    · simpa [h, run_bind, run_read _ .PC _ pc, targetPC] using yes
    · simp [h, p, RETIRE_SUCCESS]
  · simp only [executeSite, execute_BTYPE, run_bind, readA, readB, run_pure, branchTaken]
    by_cases h : a = b
    · simp [h, p, RETIRE_SUCCESS]
    · simpa [h, run_bind, run_read _ .PC _ pc, targetPC, Functions.not] using yes

private theorem jumpStep {c : EntryContext} (e : Entry c) {s : RAMMachine}
    (i w target : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (imm : BitVec 21) (table : expandedAt i = some (w, .JAL (imm, reg 0)))
    (targetPC : addr c i + sign_extend (m := 64) imm = addr c target)
    (targetEven : target % 2 = 0) :
    Prefix s (setPC s (addr c (i + w)) (addr c target)) 1 [.fetch (addr c i)] ∧
      Ready c (setPC s (addr c (i + w)) (addr c target)) target := by
  let p := put s .nextPC (addr c (i + w))
  have f := frame_trans ready.1 (frame_put c.footprint s .nextPC (addr c (i + w)) (by simp [ScratchRegister]))
  have pc : p.regs.get? .PC = some (addr c i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans ready.2
  have ob : (observe (.JAL (imm, reg 0))).run s = .ok [.fetch (addr c i)] s := by
    simp [observe, run_map, readPC _ _ ready.2]
  have ret : (get_next_pc ()).run p = .ok (addr c (i + w)) p := run_read p .nextPC _ (read_put _ _ _)
  have yes := permit_jump p (addr c target) (alignedSite c e target targetEven) (zca_of_frame f e.misa)
  refine ⟨?_, setPCReady ready.1⟩
  refine stepEffect c e s (put p .nextPC (addr c target)) i w ready site _ table _ ob ?_ _ (read_put _ _ _)
  rw [plusOffset]
  change (execute_JAL imm (reg 0)).run p = _
  simp only [execute_JAL, run_bind, ret, run_read _ .PC _ pc, targetPC, yes, run_pure]
  rfl

private theorem noData {c : EntryContext} (e : Entry c) {s : RAMMachine}
    (i w : Nat) (ready : Ready c s i) (site : i ∈ sites) (inst : instruction)
    (table : expandedAt i = some (w, inst)) (r : Register) (v : RegisterType r)
    (rs : ScratchRegister r) (rn : r ≠ .nextPC)
    (shape : ∀ m, (observe inst).run m =
      (((fun pc => [Observation.fetch pc]) <$> get_arch_pc ()) :
        SailM (List Observation)).run m)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) r v)) :
    Prefix s (writeThen s (addr c (i + w)) r v) 1 [.fetch (addr c i)] ∧
      Ready c (writeThen s (addr c (i + w)) r v) (i + w) :=
  writeStep e i w ready site inst table r v rs rn _ (by rw [shape, run_map, readPC _ _ ready.2]) effect

private theorem const14 (s : RAMMachine) (imm : BitVec 12) :
    (executeSite (.ITYPE (imm, reg 0, reg 14, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x14 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (reg 0)).run s = .ok 0 s := rfl
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private theorem const15 (s : RAMMachine) (imm : BitVec 12) :
    (executeSite (.ITYPE (imm, reg 0, reg 15, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (reg 0)).run s = .ok 0 s := rfl
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private theorem constLui15 (s : RAMMachine) (imm : BitVec 20) :
    (executeSite (.UTYPE (imm, reg 15, .LUI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (sign_extend (m := 64) (imm +++ 0#12))) := rfl

private theorem left15 (s : RAMMachine) (imm : BitVec 6) (v : Address)
    (read : s.regs.get? .x15 = some v) :
    (executeSite (.SHIFTIOP (imm, reg 15, reg 15, .SLLI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (v <<< imm.toNat)) := by
  have rx : (rX_bits (reg 15)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ read]
  simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, rx]
  have cut : Sail.BitVec.extractLsb imm ((Functions.log2_xlen : Int) - 1).toNat 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  rw [cut]
  rfl

private theorem tag13 (s : RAMMachine) (v tag : Address)
    (read : s.regs.get? .x13 = some v) (tagRead : s.regs.get? .x15 = some tag) :
    (executeSite (.RTYPE (reg 15, reg 13, reg 13, .OR))).run s =
      .ok (.Retire_Success ()) (put s .x13 (v ||| tag)) := by
  have rv : (rX_bits (reg 13)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ read]
  have rt : (rX_bits (reg 15)).run s = .ok tag s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ tagRead]
  simp only [executeSite, execute_RTYPE, run_bind, run_pure, rv, rt]
  rfl


private def Kept (s t : RAMMachine) : Prop :=
  ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = s.regs.get? r

private structure Chosen (c : EntryContext) (t : RAMMachine) (w : Nat) : Prop where
  ready : Ready c t 48
  data : t.regs.get? .x13 = some (tagged (value c))
  width : t.regs.get? .x14 = some (BitVec.ofNat 64 w)
  memory : t.mem = c.initial.mem
  regs : Kept c.initial t

private def prefixCount (w : Nat) : Nat := if w = 1 then 4 else if w = 2 then 9 else if w = 4 then 14 else 15

private def classifyTrace (c : EntryContext) (w : Nat) : List Observation :=
  let sites := if w = 1 then [2, 4, 8] else if w = 2 then [2, 4, 8, 12, 14, 16, 44, 46]
    else if w = 4 then [2, 4, 8, 12, 14, 16, 20, 22, 26, 38, 40, 42, 46]
    else [2, 4, 8, 12, 14, 16, 20, 22, 26, 30, 32, 34, 36, 46]
  [.fetch c.base, .read c.input 8] ++ sites.map (fun i => .fetch (addr c i))

private theorem pcsAdd (c : EntryContext) (off target : Nat) (imm : Address)
    (h : BitVec.ofNat 64 off + imm = BitVec.ofNat 64 target) :
    addr c off + imm = addr c target := by
  rw [BitVec.add_assoc, h]

set_option maxHeartbeats 2000000 in
private theorem width1 (c : EntryContext) (e : Entry c) (h1 : (value c).toNat < 64) :
    ∃ t, Chosen c t 1 ∧ Prefix c.initial t (prefixCount 1) (classifyTrace c 1) := by
  let q0 := writeThen c.initial (addr c 2) .x13 (value c)
  have s0 := inputStep c e
  let q1 := writeThen q0 (addr c 4) .x14 1
  have s1 : Prefix q0 q1 1 [.fetch (addr c 2)] ∧ Ready c q1 4 :=
    noData e 2 2 s0.2 (by decide) (.ITYPE (1, reg 0, reg 14, .ADDI)) rfl .x14 1
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 1)
  let q2 := writeThen q1 (addr c 8) .x15 64
  have s2 : Prefix q1 q2 1 [.fetch (addr c 4)] ∧ Ready c q2 8 :=
    noData e 4 4 s1.2 (by decide) (.ITYPE (64, reg 0, reg 15, .ADDI)) rfl .x15 64
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 64)
  let q3 := setPC q2 (addr c 12) (addr c 48)
  have s3 : Prefix q2 q3 1 [.fetch (addr c 8)] ∧ Ready c q3 48 := by
    have aReg : (put q2 .nextPC (addr c 12)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q2 .nextPC (addr c 12)).regs.get? .x15 = some 64 := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q2 .nextPC (addr c 12)) =
        .ok (value c) (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q2 .nextPC (addr c 12)) =
        .ok 64 (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ((value c).toNat < 64) := by omega
    have transition := branchStep e 8 4 48 s2.2 (by decide)
      40 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 8 48 _ (by decide))
      (by decide) (value c) 64 va vb
    simpa [branchTaken, cond, q3] using transition
  refine ⟨q3, ⟨s3.2, ?_, ?_, rfl, ?_⟩, ?_⟩
  · have w : widthClass (value c) = 1 := by
      unfold widthClass
      repeat' first | split | omega
    simp (config := {decide := true}) [q0, q1, q2, q3, read_put, read_put_other, writeThen, setPC, tagged, w, BitVec.or_zero]
  · simp (config := {decide := true}) [q0, q1, q2, q3, read_put, read_put_other, writeThen, setPC]
  · intro r hp hn hx hr hw ht
    simp [q0, q1, q2, q3, read_put, read_put_other, writeThen, setPC, hp, hn, hr, hw, ht]
  · exact prefixTrans (prefixTrans (prefixTrans (s0.1) s1.1) s2.1) s3.1

set_option maxHeartbeats 2000000 in
private theorem width2 (c : EntryContext) (e : Entry c) (h1 : (value c).toNat ≥ 64) (h2 : (value c).toNat < 16384) :
    ∃ t, Chosen c t 2 ∧ Prefix c.initial t (prefixCount 2) (classifyTrace c 2) := by
  let q0 := writeThen c.initial (addr c 2) .x13 (value c)
  have s0 := inputStep c e
  let q1 := writeThen q0 (addr c 4) .x14 1
  have s1 : Prefix q0 q1 1 [.fetch (addr c 2)] ∧ Ready c q1 4 :=
    noData e 2 2 s0.2 (by decide) (.ITYPE (1, reg 0, reg 14, .ADDI)) rfl .x14 1
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 1)
  let q2 := writeThen q1 (addr c 8) .x15 64
  have s2 : Prefix q1 q2 1 [.fetch (addr c 4)] ∧ Ready c q2 8 :=
    noData e 4 4 s1.2 (by decide) (.ITYPE (64, reg 0, reg 15, .ADDI)) rfl .x15 64
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 64)
  let q3 := put (put q2 .nextPC (addr c 12)) .PC (addr c 12)
  have s3 : Prefix q2 q3 1 [.fetch (addr c 8)] ∧ Ready c q3 12 := by
    have aReg : (put q2 .nextPC (addr c 12)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q2 .nextPC (addr c 12)).regs.get? .x15 = some 64 := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q2 .nextPC (addr c 12)) =
        .ok (value c) (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q2 .nextPC (addr c 12)) =
        .ok 64 (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 64) := by omega
    have transition := branchStep e 8 4 48 s2.2 (by decide)
      40 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 8 48 _ (by decide))
      (by decide) (value c) 64 va vb
    simpa [branchTaken, cond, q3] using transition
  let q4 := writeThen q3 (addr c 14) .x14 2
  have s4 : Prefix q3 q4 1 [.fetch (addr c 12)] ∧ Ready c q4 14 :=
    noData e 12 2 s3.2 (by decide) (.ITYPE (2, reg 0, reg 14, .ADDI)) rfl .x14 2
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 2)
  let q5 := writeThen q4 (addr c 16) .x15 16384
  have s5 : Prefix q4 q5 1 [.fetch (addr c 14)] ∧ Ready c q5 16 :=
    noData e 14 2 s4.2 (by decide) (.UTYPE (4, reg 15, .LUI)) rfl .x15 16384
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 4)
  let q6 := setPC q5 (addr c 20) (addr c 44)
  have s6 : Prefix q5 q6 1 [.fetch (addr c 16)] ∧ Ready c q6 44 := by
    have aReg : (put q5 .nextPC (addr c 20)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q5 .nextPC (addr c 20)).regs.get? .x15 = some 16384 := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q5 .nextPC (addr c 20)) =
        .ok (value c) (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q5 .nextPC (addr c 20)) =
        .ok 16384 (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ((value c).toNat < 16384) := by omega
    have transition := branchStep e 16 4 44 s5.2 (by decide)
      28 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 16 44 _ (by decide))
      (by decide) (value c) 16384 va vb
    simpa [branchTaken, cond, q6] using transition
  let q7 := writeThen q6 (addr c 46) .x15 16384
  have s7 : Prefix q6 q7 1 [.fetch (addr c 44)] ∧ Ready c q7 46 :=
    noData e 44 2 s6.2 (by decide) (.UTYPE (4, reg 15, .LUI)) rfl .x15 16384
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 4)
  let q8 := writeThen q7 (addr c 48) .x13 (value c ||| 16384)
  have s8 : Prefix q7 q8 1 [.fetch (addr c 46)] ∧ Ready c q8 48 :=
    noData e 46 2 s7.2 (by decide) (.RTYPE (reg 15, reg 13, reg 13, .OR)) rfl .x13 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl)
      (tag13 _ _ _ (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, read_put, read_put_other, writeThen, setPC])
        (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, read_put, read_put_other, writeThen, setPC]))
  refine ⟨q8, ⟨s8.2, ?_, ?_, rfl, ?_⟩, ?_⟩
  · have w : widthClass (value c) = 2 := by
      unfold widthClass
      repeat' first | split | omega
    simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC, tagged, w]
  · simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC]
  · intro r hp hn hx hr hw ht
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC, hp, hn, hr, hw, ht]
  · exact prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (s0.1) s1.1) s2.1) s3.1) s4.1) s5.1) s6.1) s7.1) s8.1

set_option maxHeartbeats 2000000 in
private theorem width4 (c : EntryContext) (e : Entry c) (h1 : (value c).toNat ≥ 64) (h2 : (value c).toNat ≥ 16384) (h3 : (value c).toNat < 1073741824) :
    ∃ t, Chosen c t 4 ∧ Prefix c.initial t (prefixCount 4) (classifyTrace c 4) := by
  let q0 := writeThen c.initial (addr c 2) .x13 (value c)
  have s0 := inputStep c e
  let q1 := writeThen q0 (addr c 4) .x14 1
  have s1 : Prefix q0 q1 1 [.fetch (addr c 2)] ∧ Ready c q1 4 :=
    noData e 2 2 s0.2 (by decide) (.ITYPE (1, reg 0, reg 14, .ADDI)) rfl .x14 1
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 1)
  let q2 := writeThen q1 (addr c 8) .x15 64
  have s2 : Prefix q1 q2 1 [.fetch (addr c 4)] ∧ Ready c q2 8 :=
    noData e 4 4 s1.2 (by decide) (.ITYPE (64, reg 0, reg 15, .ADDI)) rfl .x15 64
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 64)
  let q3 := put (put q2 .nextPC (addr c 12)) .PC (addr c 12)
  have s3 : Prefix q2 q3 1 [.fetch (addr c 8)] ∧ Ready c q3 12 := by
    have aReg : (put q2 .nextPC (addr c 12)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q2 .nextPC (addr c 12)).regs.get? .x15 = some 64 := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q2 .nextPC (addr c 12)) =
        .ok (value c) (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q2 .nextPC (addr c 12)) =
        .ok 64 (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 64) := by omega
    have transition := branchStep e 8 4 48 s2.2 (by decide)
      40 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 8 48 _ (by decide))
      (by decide) (value c) 64 va vb
    simpa [branchTaken, cond, q3] using transition
  let q4 := writeThen q3 (addr c 14) .x14 2
  have s4 : Prefix q3 q4 1 [.fetch (addr c 12)] ∧ Ready c q4 14 :=
    noData e 12 2 s3.2 (by decide) (.ITYPE (2, reg 0, reg 14, .ADDI)) rfl .x14 2
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 2)
  let q5 := writeThen q4 (addr c 16) .x15 16384
  have s5 : Prefix q4 q5 1 [.fetch (addr c 14)] ∧ Ready c q5 16 :=
    noData e 14 2 s4.2 (by decide) (.UTYPE (4, reg 15, .LUI)) rfl .x15 16384
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 4)
  let q6 := put (put q5 .nextPC (addr c 20)) .PC (addr c 20)
  have s6 : Prefix q5 q6 1 [.fetch (addr c 16)] ∧ Ready c q6 20 := by
    have aReg : (put q5 .nextPC (addr c 20)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q5 .nextPC (addr c 20)).regs.get? .x15 = some 16384 := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q5 .nextPC (addr c 20)) =
        .ok (value c) (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q5 .nextPC (addr c 20)) =
        .ok 16384 (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 16384) := by omega
    have transition := branchStep e 16 4 44 s5.2 (by decide)
      28 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 16 44 _ (by decide))
      (by decide) (value c) 16384 va vb
    simpa [branchTaken, cond, q6] using transition
  let q7 := writeThen q6 (addr c 22) .x14 4
  have s7 : Prefix q6 q7 1 [.fetch (addr c 20)] ∧ Ready c q7 22 :=
    noData e 20 2 s6.2 (by decide) (.ITYPE (4, reg 0, reg 14, .ADDI)) rfl .x14 4
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 4)
  let q8 := writeThen q7 (addr c 26) .x15 1073741824
  have s8 : Prefix q7 q8 1 [.fetch (addr c 22)] ∧ Ready c q8 26 :=
    noData e 22 4 s7.2 (by decide) (.UTYPE (0x40000, reg 15, .LUI)) rfl .x15 1073741824
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 0x40000)
  let q9 := setPC q8 (addr c 30) (addr c 38)
  have s9 : Prefix q8 q9 1 [.fetch (addr c 26)] ∧ Ready c q9 38 := by
    have aReg : (put q8 .nextPC (addr c 30)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q8 .nextPC (addr c 30)).regs.get? .x15 = some 1073741824 := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q8 .nextPC (addr c 30)) =
        .ok (value c) (put q8 .nextPC (addr c 30)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q8 .nextPC (addr c 30)) =
        .ok 1073741824 (put q8 .nextPC (addr c 30)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ((value c).toNat < 1073741824) := by omega
    have transition := branchStep e 26 4 38 s8.2 (by decide)
      12 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 26 38 _ (by decide))
      (by decide) (value c) 1073741824 va vb
    simpa [branchTaken, cond, q9] using transition
  let q10 := writeThen q9 (addr c 40) .x15 1
  have s10 : Prefix q9 q10 1 [.fetch (addr c 38)] ∧ Ready c q10 40 :=
    noData e 38 2 s9.2 (by decide) (.ITYPE (1, reg 0, reg 15, .ADDI)) rfl .x15 1
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 1)
  let q11 := writeThen q10 (addr c 42) .x15 0x80000000
  have s11 : Prefix q10 q11 1 [.fetch (addr c 40)] ∧ Ready c q11 42 :=
    noData e 40 2 s10.2 (by decide) (.SHIFTIOP (31, reg 15, reg 15, .SLLI)) rfl .x15 0x80000000
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (left15 _ 31 1 (by simp (config := {decide := true}) [q10, read_put, read_put_other, writeThen]))
  let q12 := setPC q11 (addr c 44) (addr c 46)
  have s12 : Prefix q11 q12 1 [.fetch (addr c 42)] ∧ Ready c q12 46 :=
    jumpStep e 42 2 46 s11.2 (by decide) 4 rfl (pcsAdd c 42 46 _ (by decide)) (by decide)
  let q13 := writeThen q12 (addr c 48) .x13 (value c ||| 0x80000000)
  have s13 : Prefix q12 q13 1 [.fetch (addr c 46)] ∧ Ready c q13 48 :=
    noData e 46 2 s12.2 (by decide) (.RTYPE (reg 15, reg 13, reg 13, .OR)) rfl .x13 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl)
      (tag13 _ _ _ (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, read_put, read_put_other, writeThen, setPC])
        (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, read_put, read_put_other, writeThen, setPC]))
  refine ⟨q13, ⟨s13.2, ?_, ?_, rfl, ?_⟩, ?_⟩
  · have w : widthClass (value c) = 4 := by
      unfold widthClass
      repeat' first | split | omega
    simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, read_put, read_put_other, writeThen, setPC, tagged, w]
  · simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, read_put, read_put_other, writeThen, setPC]
  · intro r hp hn hx hr hw ht
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, read_put, read_put_other, writeThen, setPC, hp, hn, hr, hw, ht]
  · exact prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (s0.1) s1.1) s2.1) s3.1) s4.1) s5.1) s6.1) s7.1) s8.1) s9.1) s10.1) s11.1) s12.1) s13.1

set_option maxHeartbeats 2000000 in
private theorem width8 (c : EntryContext) (e : Entry c) (h1 : (value c).toNat ≥ 64) (h2 : (value c).toNat ≥ 16384) (h3 : (value c).toNat ≥ 1073741824) :
    ∃ t, Chosen c t 8 ∧ Prefix c.initial t (prefixCount 8) (classifyTrace c 8) := by
  let q0 := writeThen c.initial (addr c 2) .x13 (value c)
  have s0 := inputStep c e
  let q1 := writeThen q0 (addr c 4) .x14 1
  have s1 : Prefix q0 q1 1 [.fetch (addr c 2)] ∧ Ready c q1 4 :=
    noData e 2 2 s0.2 (by decide) (.ITYPE (1, reg 0, reg 14, .ADDI)) rfl .x14 1
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 1)
  let q2 := writeThen q1 (addr c 8) .x15 64
  have s2 : Prefix q1 q2 1 [.fetch (addr c 4)] ∧ Ready c q2 8 :=
    noData e 4 4 s1.2 (by decide) (.ITYPE (64, reg 0, reg 15, .ADDI)) rfl .x15 64
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 64)
  let q3 := put (put q2 .nextPC (addr c 12)) .PC (addr c 12)
  have s3 : Prefix q2 q3 1 [.fetch (addr c 8)] ∧ Ready c q3 12 := by
    have aReg : (put q2 .nextPC (addr c 12)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q2 .nextPC (addr c 12)).regs.get? .x15 = some 64 := by
      simp (config := {decide := true}) [q0, q1, q2, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q2 .nextPC (addr c 12)) =
        .ok (value c) (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q2 .nextPC (addr c 12)) =
        .ok 64 (put q2 .nextPC (addr c 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 64) := by omega
    have transition := branchStep e 8 4 48 s2.2 (by decide)
      40 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 8 48 _ (by decide))
      (by decide) (value c) 64 va vb
    simpa [branchTaken, cond, q3] using transition
  let q4 := writeThen q3 (addr c 14) .x14 2
  have s4 : Prefix q3 q4 1 [.fetch (addr c 12)] ∧ Ready c q4 14 :=
    noData e 12 2 s3.2 (by decide) (.ITYPE (2, reg 0, reg 14, .ADDI)) rfl .x14 2
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 2)
  let q5 := writeThen q4 (addr c 16) .x15 16384
  have s5 : Prefix q4 q5 1 [.fetch (addr c 14)] ∧ Ready c q5 16 :=
    noData e 14 2 s4.2 (by decide) (.UTYPE (4, reg 15, .LUI)) rfl .x15 16384
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 4)
  let q6 := put (put q5 .nextPC (addr c 20)) .PC (addr c 20)
  have s6 : Prefix q5 q6 1 [.fetch (addr c 16)] ∧ Ready c q6 20 := by
    have aReg : (put q5 .nextPC (addr c 20)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q5 .nextPC (addr c 20)).regs.get? .x15 = some 16384 := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q5 .nextPC (addr c 20)) =
        .ok (value c) (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q5 .nextPC (addr c 20)) =
        .ok 16384 (put q5 .nextPC (addr c 20)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 16384) := by omega
    have transition := branchStep e 16 4 44 s5.2 (by decide)
      28 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 16 44 _ (by decide))
      (by decide) (value c) 16384 va vb
    simpa [branchTaken, cond, q6] using transition
  let q7 := writeThen q6 (addr c 22) .x14 4
  have s7 : Prefix q6 q7 1 [.fetch (addr c 20)] ∧ Ready c q7 22 :=
    noData e 20 2 s6.2 (by decide) (.ITYPE (4, reg 0, reg 14, .ADDI)) rfl .x14 4
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 4)
  let q8 := writeThen q7 (addr c 26) .x15 1073741824
  have s8 : Prefix q7 q8 1 [.fetch (addr c 22)] ∧ Ready c q8 26 :=
    noData e 22 4 s7.2 (by decide) (.UTYPE (0x40000, reg 15, .LUI)) rfl .x15 1073741824
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (constLui15 _ 0x40000)
  let q9 := put (put q8 .nextPC (addr c 30)) .PC (addr c 30)
  have s9 : Prefix q8 q9 1 [.fetch (addr c 26)] ∧ Ready c q9 30 := by
    have aReg : (put q8 .nextPC (addr c 30)).regs.get? .x13 = some (value c) := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC]
    have bReg : (put q8 .nextPC (addr c 30)).regs.get? .x15 = some 1073741824 := by
      simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, read_put, read_put_other, writeThen, setPC]
    have va : (rX_bits (reg 13)).run (put q8 .nextPC (addr c 30)) =
        .ok (value c) (put q8 .nextPC (addr c 30)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ aReg]
    have vb : (rX_bits (reg 15)).run (put q8 .nextPC (addr c 30)) =
        .ok 1073741824 (put q8 .nextPC (addr c 30)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ bReg]
    have cond : ¬ ((value c).toNat < 1073741824) := by omega
    have transition := branchStep e 26 4 38 s8.2 (by decide)
      12 .BLTU (reg 15) (reg 13) rfl (.inl rfl) (pcsAdd c 26 38 _ (by decide))
      (by decide) (value c) 1073741824 va vb
    simpa [branchTaken, cond, q9] using transition
  let q10 := writeThen q9 (addr c 32) .x14 8
  have s10 : Prefix q9 q10 1 [.fetch (addr c 30)] ∧ Ready c q10 32 :=
    noData e 30 2 s9.2 (by decide) (.ITYPE (8, reg 0, reg 14, .ADDI)) rfl .x14 8
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const14 _ 8)
  let q11 := writeThen q10 (addr c 34) .x15 3
  have s11 : Prefix q10 q11 1 [.fetch (addr c 32)] ∧ Ready c q11 34 :=
    noData e 32 2 s10.2 (by decide) (.ITYPE (3, reg 0, reg 15, .ADDI)) rfl .x15 3
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const15 _ 3)
  let q12 := writeThen q11 (addr c 36) .x15 0xc000000000000000
  have s12 : Prefix q11 q12 1 [.fetch (addr c 34)] ∧ Ready c q12 36 :=
    noData e 34 2 s11.2 (by decide) (.SHIFTIOP (62, reg 15, reg 15, .SLLI)) rfl .x15 0xc000000000000000
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (left15 _ 62 3 (by simp (config := {decide := true}) [q11, read_put, read_put_other, writeThen]))
  let q13 := setPC q12 (addr c 38) (addr c 46)
  have s13 : Prefix q12 q13 1 [.fetch (addr c 36)] ∧ Ready c q13 46 :=
    jumpStep e 36 2 46 s12.2 (by decide) 10 rfl (pcsAdd c 36 46 _ (by decide)) (by decide)
  let q14 := writeThen q13 (addr c 48) .x13 (value c ||| 0xc000000000000000)
  have s14 : Prefix q13 q14 1 [.fetch (addr c 46)] ∧ Ready c q14 48 :=
    noData e 46 2 s13.2 (by decide) (.RTYPE (reg 15, reg 13, reg 13, .OR)) rfl .x13 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl)
      (tag13 _ _ _ (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, read_put, read_put_other, writeThen, setPC])
        (by simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, read_put, read_put_other, writeThen, setPC]))
  refine ⟨q14, ⟨s14.2, ?_, ?_, rfl, ?_⟩, ?_⟩
  · have w : widthClass (value c) = 8 := by
      unfold widthClass
      repeat' first | split | omega
    simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, read_put, read_put_other, writeThen, setPC, tagged, w]
  · simp (config := {decide := true}) [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, read_put, read_put_other, writeThen, setPC]
  · intro r hp hn hx hr hw ht
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, read_put, read_put_other, writeThen, setPC, hp, hn, hr, hw, ht]
  · exact prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (prefixTrans (s0.1) s1.1) s2.1) s3.1) s4.1) s5.1) s6.1) s7.1) s8.1) s9.1) s10.1) s11.1) s12.1) s13.1) s14.1

private theorem chosen (c : EntryContext) (e : Entry c) :
    let w := widthClass (value c)
    ∃ t, Chosen c t w ∧ Prefix c.initial t (prefixCount w) (classifyTrace c w) := by
  by_cases h1 : (value c).toNat < 64
  · simpa [widthClass, h1] using width1 c e h1
  by_cases h2 : (value c).toNat < 16384
  · simpa [widthClass, h1, h2] using width2 c e (by omega) h2
  by_cases h4 : (value c).toNat < 1073741824
  · simpa [widthClass, h1, h2, h4] using width4 c e (by omega) (by omega) h4
  · simpa [widthClass, h1, h2, h4] using width8 c e (by omega) (by omega) (by omega)

#print axioms fetch_at
#print axioms runAt
#print axioms chosen

end Quic.Vput.RISCV64
