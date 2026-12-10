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

private theorem keptTrans {s t u : RAMMachine} (a : Kept s t) (b : Kept t u) : Kept s u :=
  fun r p n x d w c => (b r p n x d w c).trans (a r p n x d w c)

private structure CapacityReady (c : EntryContext) (t : RAMMachine) (w : Nat) (enough : Bool) : Prop where
  ready : Ready c t (if enough then 54 else 78)
  data : t.regs.get? .x13 = some (tagged (value c))
  width : t.regs.get? .x14 = some (BitVec.ofNat 64 w)
  memory : t.mem = c.initial.mem
  regs : Kept c.initial t

private def capacityTrace (c : EntryContext) : List Observation :=
  [.fetch (addr c 48), .read c.capacity 8, .fetch (addr c 50)]

private theorem capacityCheck (c : EntryContext) (e : Entry c) (s : RAMMachine)
    (selected : Chosen c s (widthClass (value c))) :
    ∃ t, CapacityReady c t (widthClass (value c)) (fits (value c) (available c)) ∧
      Prefix s t 2 (capacityTrace c) := by
  let w := widthClass (value c)
  have small : w < 2^64 := by
    change widthClass (value c) < _
    unfold widthClass
    repeat' first | split | decide
  have cap := (selected.regs .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.capacityReg
  have rd : (rX_bits (reg 11)).run s = .ok c.capacity s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ cap]
  have obs : (observe (.LOAD (0, reg 11, reg 15, false, 8))).run s =
      .ok [.fetch (addr c 48), .read c.capacity 8] s := by
    simp only [observe, run_bind, run_map, run_pure, readPC _ _ selected.ready.2]
    rw [rd]
    simp [show sign_extend (m := 64) (0#12) = 0#64 by rfl]
  let a := put s .nextPC (addr c 50)
  let q := writeThen s (addr c 50) .x15 (available c)
  have f := frame_trans selected.ready.1 (frame_put _ s .nextPC (addr c 50) (by simp [ScratchRegister]))
  have readCap : a.regs.get? .x11 = some c.capacity := (read_put_other s .nextPC .x11 _ (by decide)).trans cap
  have rx : (rX_bits (reg 11)).run a = .ok c.capacity a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x11 _ readCap]
  have grant := mappedLoad c e a f (reg 11) c.capacity rx e.unmaskedCapacity e.capacityScope e.readCapacity e.capacityAligned
  have load := writeStep e 48 2 selected.ready (by decide) (.LOAD (0, reg 11, reg 15, false, 8)) rfl
    .x15 (available c) (by simp [ScratchRegister]) (by decide) _ obs
    (executeLoad a (reg 11) (reg 15) _ grant)
  let b := put q .nextPC (addr c 54)
  have brA : b.regs.get? .x15 = some (available c) := by
    simp (config := {decide := true}) [b, q, writeThen, read_put, read_put_other]
  have brB : b.regs.get? .x14 = some (BitVec.ofNat 64 w) := by
    simp (config := {decide := true}) [b, q, writeThen, read_put, read_put_other, selected.width, w]
  have ra : (rX_bits (reg 15)).run b = .ok (available c) b := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read b .x15 _ brA]
  have rb : (rX_bits (reg 14)).run b = .ok (BitVec.ofNat 64 w) b := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read b .x14 _ brB]
  have branch := branchStep e 50 4 78 load.2 (by decide) 28 .BLTU (reg 14) (reg 15) rfl (.inl rfl)
    (pcsAdd c 50 78 _ (by decide)) (by decide) (available c) (BitVec.ofNat 64 w) ra rb
  by_cases h : (available c).toNat < w
  · have bstep : Prefix q (setPC q (addr c 54) (addr c 78)) 1 [.fetch (addr c 50)] ∧
        Ready c (setPC q (addr c 54) (addr c 78)) 78 := by
      simpa [branchTaken, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, h] using branch
    have nofit : fits (value c) (available c) = false := by simpa [fits, w] using (Nat.not_le_of_gt h)
    rw [nofit]
    refine ⟨_, ⟨bstep.2, ?_, ?_, selected.memory, ?_⟩, prefixTrans load.1 bstep.1⟩
    · simp (config := {decide := true}) [q, setPC, writeThen, read_put_other, selected.data]
    · simp (config := {decide := true}) [q, setPC, writeThen, read_put_other, selected.width]
    · apply keptTrans selected.regs
      intro r hp hn hx hd hw ht
      simp [q, setPC, writeThen, read_put_other, hp, hn, ht]
  · have bstep : Prefix q (put b .PC (addr c 54)) 1 [.fetch (addr c 50)] ∧
        Ready c (put b .PC (addr c 54)) 54 := by
      simpa [branchTaken, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, h] using branch
    have fit : fits (value c) (available c) = true := by
      have le : w ≤ (available c).toNat := by omega
      simpa [fits, w] using le
    rw [fit]
    refine ⟨_, ⟨bstep.2, ?_, ?_, selected.memory, ?_⟩, prefixTrans load.1 bstep.1⟩
    · simp (config := {decide := true}) [b, q, writeThen, read_put_other, selected.data]
    · simp (config := {decide := true}) [b, q, writeThen, read_put_other, selected.width]
    · apply keptTrans selected.regs
      intro r hp hn hx hd hw ht
      simp [b, q, writeThen, read_put_other, hp, hn, ht]

private def finishTrace (c : EntryContext) (ok : Bool) : List Observation :=
  let i := if ok then 74 else 78
  [.fetch (addr c i), .fetch (addr c (i + 2)), .returnTo c.target]

private structure Returned (c : EntryContext) (s t : RAMMachine) (status : Address) : Prop where
  code : t.regs.get? .x10 = some status
  pc : t.regs.get? .PC = some c.target
  memory : t.mem = s.mem
  frame : Kept s t

private theorem linkMask (target : Address) (aligned : Sail.BitVec.access target 0 = 0#1) :
    target &&& ~~~1#64 = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lsb : target.getLsbD 0 = false := by
    change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
    cases h : target.getLsbD 0 <;> simp_all
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
  by_cases z : i = 0
  · subst i
    simp only [lsb, Bool.false_and]
  · simp [z, hi]

private theorem const10 (s : RAMMachine) (imm : BitVec 12) :
    (executeSite (.ITYPE (imm, reg 0, reg 10, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x10 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (reg 0)).run s = .ok 0 s := rfl
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private theorem finish {c : EntryContext} (e : Entry c) (s : RAMMachine) (ok : Bool)
    (ready : Ready c s (if ok then 74 else 78))
    (link : s.regs.get? .x1 = some c.target) :
    ∃ t, Prefix s t 2 (finishTrace c ok) ∧ Returned c s t (if ok then 0 else 1) := by
  let i : Nat := if ok then 74 else 78
  let code : Address := if ok then 0 else 1
  let a := writeThen s (addr c (i + 2)) .x10 code
  let b := put a .nextPC (addr c (i + 4))
  let t := setPC a (addr c (i + 4)) c.target
  have iadd : i + 2 + 2 = i + 4 := by omega
  have first : Prefix s a 1 [.fetch (addr c i)] ∧ Ready c a (i + 2) := by
    cases ok
    · exact noData e 78 2 ready (by decide) (.ITYPE (1, reg 0, reg 10, .ADDI)) rfl .x10 1
        (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const10 _ 1)
    · exact noData e 74 2 ready (by decide) (.ITYPE (0, reg 0, reg 10, .ADDI)) rfl .x10 0
        (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (const10 _ 0)
  have atLink : a.regs.get? .x1 = some c.target := by
    simp (config := {decide := true}) [a, writeThen, read_put_other, link]
  have rd : (rX_bits (reg 1)).run a = .ok c.target a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x1 _ atLink]
  have obs : (observe (.JALR (0, reg 1, reg 0))).run a =
      .ok [.fetch (addr c (i + 2)), .returnTo c.target] a := by
    simp only [observe, run_bind, run_map, run_pure, readPC _ _ first.2.2]
    change ((rX_bits (reg 1) >>= fun x =>
      pure [.fetch (addr c (i + 2)), .returnTo (x &&& ~~~1#64)]) :
      SailM (List Observation)).run a = _
    simp only [run_bind, rd, run_pure, linkMask c.target e.targetAligned]
  have second : Prefix a t 1 [.fetch (addr c (i + 2)), .returnTo c.target] := by
    have f := frame_trans first.2.1 (frame_put c.footprint a .nextPC (addr c (i + 4)) (by simp [ScratchRegister]))
    have linkB : b.regs.get? .x1 = some c.target := (read_put_other a .nextPC .x1 _ (by decide)).trans atLink
    refine stepEffect c e a (put b .nextPC c.target) (i + 2) 2 first.2
      (by cases ok <;> decide) _ (by cases ok <;> rfl) _ obs ?_ _ (read_put _ _ _)
    rw [plusOffset, iadd]
    exact run_link_return b c.target (addr c (i + 4)) linkB (read_put _ _ _)
      e.targetAligned (zca_of_frame f e.misa) (landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege)
  refine ⟨t, prefixTrans first.1 second, ⟨?_, read_put _ _ _, rfl, ?_⟩⟩
  · simp (config := {decide := true}) [t, a, setPC, writeThen, read_put, read_put_other, code]
  · intro r hp hn hx hd hw ht
    simp [t, a, setPC, writeThen, read_put_other, hp, hn, hx]

private theorem short (c : EntryContext) (e : Entry c) (small : fits (value c) (available c) = false) :
    let w := widthClass (value c)
    ∃ t, final c = .ok (some (classifyTrace c w ++ capacityTrace c ++ finishTrace c false)) t ∧
      Returned c c.initial t 1 := by
  obtain ⟨s, selected, pre⟩ := chosen c e
  obtain ⟨r, ready, cap⟩ := capacityCheck c e s selected
  rw [small] at ready
  have link := (ready.regs .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.link
  obtain ⟨t, ret, done⟩ := finish e r false ready.ready link
  have full := prefixTrans (prefixTrans pre cap) ret 0
  refine ⟨t, ?_, ⟨done.code, done.pc, done.memory.trans ready.memory, keptTrans ready.regs done.frame⟩⟩
  have steps : fuel c = 2 + (2 + prefixCount (widthClass (value c))) := by
    simp only [fuel, prefixCount, small, Bool.false_eq_true, if_false]
    omega
  have zero : (run 0).run t = .ok (some []) t := rfl
  rw [final, steps]
  simpa only [Nat.zero_add, run_bind, zero, run_pure, Option.map_some, List.append_nil] using full

open Quic.RISCV64.WordRAM

private theorem executeWordStore (s t : RAMMachine) (data : Address)
    (read : (rX_bits (reg 14)).run s = .ok data s)
    (write : (vmem_write (reg 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (executeSite (.STORE (0, reg 14, reg 12, 8))).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (Int.toNat (8 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [executeSite, execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem storeWordMapped (s : RAMMachine) (address physical data : Address)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x12 = some address) (source : s.regs.get? .x14 = some data) :
    (executeSite (.STORE (0, reg 14, reg 12, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical data) := by
  have rp : (rX_bits (reg 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (reg 14)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 data source]
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned data
  have access : (vmem_write (reg 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact executeWordStore s _ data rd access

private theorem storeByteMapped (s : RAMMachine) (address physical data : Address)
    (ram : OrdinaryByteWrite s address physical)
    (pointer : s.regs.get? .x15 = some address) (source : s.regs.get? .x13 = some data) :
    (executeSite (.STORE (0, reg 13, reg 15, 1))).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.setWidth 8)) := by
  have rp : (rX_bits (reg 15)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 address pointer]
  have rd : (rX_bits (reg 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
  have access := registerByteWrite (off := 0) (reg 15) rp (by simpa using ram) (data.setWidth 8)
  have width : ((PreSail.assert (Int.toNat (1 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) = data.setWidth 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [executeSite, execute_STORE, run_bind, run_pure, width, rd]
  erw [low, access]
  rfl

private theorem readStore (s : RAMMachine) (pc address : Address) (src dst : regidx) (n : Int)
    (atPC : s.regs.get? .PC = some pc)
    (source : (rX_bits dst).run s = .ok address s) :
    (observe (.STORE (0, src, dst, n))).run s = .ok [.fetch pc, .write address n.toNat] s := by
  simp only [observe, run_bind, run_map, run_pure, readPC _ _ atPC, source]
  simp [show sign_extend (m := 64) (0#12) = 0#64 by rfl]

private def storeThenWord (s : RAMMachine) (next physical word : Address) : RAMMachine :=
  put (patchWord (put s .nextPC next) physical word) .PC next

private theorem patchWordReg (s : RAMMachine) (physical word : Address) :
    (patchWord s physical word).regs = s.regs := by
  unfold patchWord
  induction List.range 8 generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem stageWidth {c : EntryContext} (e : Entry c) {s : RAMMachine} {w : Nat}
    (ready : Ready c s 54) (output : s.regs.get? .x12 = some c.output)
    (width : s.regs.get? .x14 = some (BitVec.ofNat 64 w)) :
    let t := storeThenWord s (addr c 56) c.physical (BitVec.ofNat 64 w)
    Prefix s t 1 [.fetch (addr c 54), .write c.output 8] ∧ Ready c t 56 := by
  let a := put s .nextPC (addr c 56)
  let b := patchWord a c.physical (BitVec.ofNat 64 w)
  have f := frame_trans ready.1 (frame_put _ s .nextPC (addr c 56) (by simp [ScratchRegister]))
  have output' : a.regs.get? .x12 = some c.output := (read_put_other s .nextPC .x12 _ (by decide)).trans output
  have width' : a.regs.get? .x14 = some (BitVec.ofNat 64 w) := (read_put_other s .nextPC .x14 _ (by decide)).trans width
  have access := e.wordRAM.transport c.initial a c.output c.physical f e.writeWidth
  have rd : (rX_bits (reg 12)).run s = .ok c.output s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 _ output]
  have outs : ProtectedFrame c.footprint a b :=
    frame_patchWord _ _ _ _ (fun i h => e.outputUnprotected i (by omega))
  refine ⟨?_, ⟨frame_trans (frame_trans f outs) (frame_put _ b .PC _ (by simp [ScratchRegister])),
    read_put _ _ _⟩⟩
  refine stepEffect c e s b 54 2 ready (by decide) (.STORE (0, reg 14, reg 12, 8)) rfl _
    (readStore _ _ _ _ _ 8 ready.2 rd) ?_ _ ?_
  · rw [plusOffset]
    exact storeWordMapped a c.output c.physical _ access e.outputAligned output' width'
  · change b.regs.get? .nextPC = some (addr c 56)
    rw [show b.regs = a.regs from patchWordReg _ _ _]
    exact read_put _ _ _

private def storeThenByte (s : RAMMachine) (next physical : Address) (v : BitVec 8) : RAMMachine :=
  put (patchRAM (put s .nextPC next) physical v) .PC next

private theorem r15_sub1 (s : RAMMachine) (v : Address) (h : s.regs.get? .x15 = some v) :
    (executeSite (.ITYPE (-1, reg 15, reg 15, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (v - 1)) := by
  have r : (rX_bits (reg 15)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ h]
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, r, BitVec.sub_eq_add_neg]
  rfl

private theorem r14_sub1 (s : RAMMachine) (v : Address) (h : s.regs.get? .x14 = some v) :
    (executeSite (.ITYPE (-1, reg 14, reg 14, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x14 (v - 1)) := by
  have r : (rX_bits (reg 14)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ h]
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, r, BitVec.sub_eq_add_neg]
  rfl

private theorem r13_shr8 (s : RAMMachine) (v : Address) (h : s.regs.get? .x13 = some v) :
    (executeSite (.SHIFTIOP (8, reg 13, reg 13, .SRLI))).run s =
      .ok (.Retire_Success ()) (put s .x13 (v >>> 8)) := by
  have r : (rX_bits (reg 13)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ h]
  simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, r]
  rfl

private theorem wirePrev (out : Address) (n : Nat) :
    wireAddress out (n + 1) - 1 = wireAddress out n := by
  simp only [wireAddress, ← Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

private theorem countPrev (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem stageByte {c : EntryContext} (e : Entry c) {s : RAMMachine} {i : Nat} (lt : i < 8)
    (ready : Ready c s 64)
    (cursor : s.regs.get? .x15 = some (wireAddress c.output i))
    (v : Address) (value : s.regs.get? .x13 = some v) :
    let t := storeThenByte s (addr c 68) (wireAddress c.physical i) (v.setWidth 8)
    Prefix s t 1 [.fetch (addr c 64), .write (wireAddress c.output i) 1] ∧ Ready c t 68 := by
  let a := put s .nextPC (addr c 68)
  let b := patchRAM a (wireAddress c.physical i) (v.setWidth 8)
  have f := frame_trans ready.1 (frame_put _ s .nextPC (addr c 68) (by simp [ScratchRegister]))
  have access := e.platform.transportWrite c.initial a _ _ f.1 f.2 (e.writeByte i lt)
  have rx : (rX_bits (reg 15)).run s = .ok (wireAddress c.output i) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ cursor]
  have cursor' : a.regs.get? .x15 = some (wireAddress c.output i) :=
    (read_put_other s .nextPC .x15 _ (by decide)).trans cursor
  have value' : a.regs.get? .x13 = some v := (read_put_other s .nextPC .x13 _ (by decide)).trans value
  have outs : ProtectedFrame c.footprint a b :=
    frame_patch _ _ _ _ (e.outputUnprotected (8 + i) (by omega))
  refine ⟨?_, ⟨frame_trans (frame_trans f outs) (frame_put _ b .PC _ (by simp [ScratchRegister])),
    read_put _ _ _⟩⟩
  refine stepEffect c e s b 64 4 ready (by decide) (.STORE (0, reg 13, reg 15, 1))
    rfl _ (readStore _ _ _ _ _ 1 ready.2 rx) ?_ _ ?_
  · rw [plusOffset]
    exact storeByteMapped a (wireAddress c.output i) (wireAddress c.physical i) v access cursor' value'
  · exact read_put _ _ _

private def blockTrace (c : EntryContext) (n : Nat) : List Observation :=
  [.fetch (addr c 62), .fetch (addr c 64), .write (wireAddress c.output n) 1,
   .fetch (addr c 68), .fetch (addr c 70), .fetch (addr c 72)]

private theorem encodeBlock {c : EntryContext} (e : Entry c) {s : RAMMachine} {n : Nat} (lt : n < 8)
    (ready : Ready c s 62) (v : Address)
    (source : s.regs.get? .x13 = some v)
    (count : s.regs.get? .x14 = some (BitVec.ofNat 64 (n + 1)))
    (cursor : s.regs.get? .x15 = some (wireAddress c.output (n + 1))) :
    ∃ t, Prefix s t 5 (blockTrace c n) ∧ Ready c t (if n = 0 then 74 else 62) ∧
      t.regs.get? .x13 = some (v >>> 8) ∧ t.regs.get? .x14 = some (BitVec.ofNat 64 n) ∧
      t.regs.get? .x15 = some (wireAddress c.output n) ∧
      t.mem = (patchRAM s (wireAddress c.physical n) (v.setWidth 8)).mem ∧ Kept s t := by
  let a := writeThen s (addr c 64) .x15 (wireAddress c.output n)
  have atA : Prefix s a 1 [.fetch (addr c 62)] ∧ Ready c a 64 := by
    refine noData e 62 2 ready (by decide) (.ITYPE (-1, reg 15, reg 15, .ADDI)) rfl .x15 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) ?_
    simpa only [wirePrev] using r15_sub1 (put s .nextPC (addr c 64)) (wireAddress c.output (n + 1))
      ((read_put_other s .nextPC .x15 _ (by decide)).trans cursor)
  let b := storeThenByte a (addr c 68) (wireAddress c.physical n) (v.setWidth 8)
  have aCur : a.regs.get? .x15 = some (wireAddress c.output n) := by
    simp (config := {decide := true}) [a, writeThen, read_put, read_put_other]
  have aData : a.regs.get? .x13 = some v := by
    simp (config := {decide := true}) [a, writeThen, read_put_other, source]
  have atB := stageByte e lt atA.2 aCur v aData
  let d := writeThen b (addr c 70) .x13 (v >>> 8)
  have atD : Prefix b d 1 [.fetch (addr c 68)] ∧ Ready c d 70 := by
    refine noData e 68 2 atB.2 (by decide) (.SHIFTIOP (8, reg 13, reg 13, .SRLI)) rfl .x13 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (r13_shr8 _ v ?_)
    simp (config := {decide := true}) [b, a, storeThenByte, patchRAM, writeThen, read_put_other, source]
  let g := writeThen d (addr c 72) .x14 (BitVec.ofNat 64 n)
  have atG : Prefix d g 1 [.fetch (addr c 70)] ∧ Ready c g 72 := by
    refine noData e 70 2 atD.2 (by decide) (.ITYPE (-1, reg 14, reg 14, .ADDI)) rfl .x14 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) ?_
    refine (countPrev n) ▸ r14_sub1 (put d .nextPC (addr c 72)) _ ?_
    simp (config := {decide := true}) [d, b, a, storeThenByte, patchRAM, writeThen, read_put_other, count]
  let p := put g .nextPC (addr c 74)
  have x14 : p.regs.get? .x14 = some (BitVec.ofNat 64 n) := by
    simp (config := {decide := true}) [p, g, writeThen, read_put, read_put_other]
  have r14 : (rX_bits (reg 14)).run p = .ok (BitVec.ofNat 64 n) p := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x14 _ x14]
  have r0 : (rX_bits (reg 0)).run p = .ok 0 p := rfl
  have back := branchStep e 72 2 62 atG.2 (by decide) (-10) .BNE (reg 0) (reg 14) rfl (.inr rfl)
    (pcsAdd c 72 62 _ (by decide)) (by decide) (BitVec.ofNat 64 n) 0 r14 r0
  have loopTest : branchTaken .BNE (BitVec.ofNat 64 n) 0 = decide (n ≠ 0) := by
    have same : (BitVec.ofNat 64 n : Address) = 0 ↔ n = 0 := by
      constructor
      · intro h
        have hn := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt (by omega : n < 2^64)] using hn
      · rintro rfl
        rfl
    by_cases h : n = 0
    · simp [branchTaken, h]
    · have notZero : (BitVec.ofNat 64 n : Address) ≠ 0#64 := fun h' => h (same.mp h')
      simp [branchTaken, h, notZero]
  simp only [loopTest] at back
  have head := prefixTrans (prefixTrans (prefixTrans atA.1 atB.1) atD.1) atG.1
  by_cases zero : n = 0
  · simp only [zero, ne_self_iff_false, decide_false, Bool.false_eq_true, if_false] at back
    simp only [if_pos zero]
    refine ⟨_, prefixTrans head back.1, back.2, ?_, ?_, ?_, rfl, ?_⟩ <;>
      simp (config := {decide := true}) [p, g, d, b, a, writeThen, storeThenByte, patchRAM, read_put, read_put_other]
    intro r hp hn hx hd hw ht
    simp [p, g, d, b, a, writeThen, storeThenByte, patchRAM, read_put_other, hp, hn, hd, hw, ht]
  · simp [zero] at back
    simp only [if_neg zero]
    refine ⟨_, prefixTrans head back.1, back.2, ?_, ?_, ?_, rfl, ?_⟩ <;>
      simp (config := {decide := true}) [setPC, g, d, b, a, writeThen, storeThenByte, patchRAM, read_put, read_put_other]
    intro r hp hn hx hd hw ht
    simp [setPC, g, d, b, a, writeThen, storeThenByte, patchRAM, read_put_other, hp, hn, hd, hw, ht]

private def encodeMemory (physical : Address) : Nat → Address → RAMMachine → RAMMachine
  | 0, _, s => s
  | n + 1, v, s => encodeMemory physical n (v >>> 8)
      (patchRAM s (wireAddress physical n) (v.setWidth 8))

private theorem encodeMemory_congr (physical : Address) (n : Nat) (v : Address)
    {s t : RAMMachine} (same : s.mem = t.mem) :
    (encodeMemory physical n v s).mem = (encodeMemory physical n v t).mem := by
  induction n generalizing v s t with
  | zero => exact same
  | succ n ih =>
    apply ih
    simp [patchRAM, same]

private def encodeTrace (c : EntryContext) : Nat → List Observation
  | 0 => finishTrace c true
  | n + 1 => blockTrace c n ++ encodeTrace c n

private theorem encodeRegs (physical : Address) (m : RAMMachine) (n : Nat) (v : Address) :
    (encodeMemory physical n v m).regs = m.regs := by
  induction n generalizing m v with
  | zero => rfl
  | succ n ih => exact ih _ _

private theorem encodeLoop (c : EntryContext) (e : Entry c) (s : RAMMachine)
    (n : Nat) (small : n ≤ 8) (ready : Ready c s (if n = 0 then 74 else 62))
    (v : Address) (source : s.regs.get? .x13 = some v)
    (count : s.regs.get? .x14 = some (BitVec.ofNat 64 n))
    (cursor : s.regs.get? .x15 = some (wireAddress c.output n))
    (link : s.regs.get? .x1 = some c.target) :
    ∃ t, Prefix s t (2 + 5 * n) (encodeTrace c n) ∧
      Returned c (encodeMemory c.physical n v s) t 0 := by
  induction n generalizing s v with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using finish e s true (by simpa using ready) link
  | succ n ih =>
    obtain ⟨u, step, next, src, cnt, cur, mem, regs⟩ :=
      encodeBlock e (by omega) (by simpa using ready) v source count cursor
    have link' := (regs .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans link
    obtain ⟨t, rest, done⟩ := ih u (by omega) next (v >>> 8) src cnt cur link'
    refine ⟨t, ?_, ⟨done.code, done.pc, done.memory.trans (encodeMemory_congr _ _ _ mem), ?_⟩⟩
    · have full := prefixTrans step rest
      rw [show 2 + 5 * (n + 1) = (2 + 5 * n) + 5 by omega]
      exact full
    · intro r hp hn hx hd hw ht
      rw [done.frame r hp hn hx hd hw ht, encodeRegs, regs r hp hn hx hd hw ht, encodeRegs]

private theorem addi15 (s : RAMMachine) (v : Address) (read : s.regs.get? .x12 = some v) :
    (executeSite (.ITYPE (8, reg 12, reg 15, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (v + 8)) := by
  have rx : (rX_bits (reg 12)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 _ read]
  simp only [executeSite, execute_ITYPE, run_bind, run_pure, rx]
  rfl

private theorem add15 (s : RAMMachine) (v w : Address) (readA : s.regs.get? .x15 = some v)
    (readB : s.regs.get? .x14 = some w) :
    (executeSite (.RTYPE (reg 14, reg 15, reg 15, .ADD))).run s =
      .ok (.Retire_Success ()) (put s .x15 (v + w)) := by
  have ra : (rX_bits (reg 15)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ readA]
  have rb : (rX_bits (reg 14)).run s = .ok w s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ readB]
  simp only [executeSite, execute_RTYPE, run_bind, run_pure, ra, rb]
  rfl

private def launchTrace (c : EntryContext) : List Observation :=
  [.fetch (addr c 54), .write c.output 8, .fetch (addr c 56), .fetch (addr c 60)]

private theorem patchWordMem (m n : RAMMachine) (physical word : Address) (same : m.mem = n.mem) :
    (patchWord m physical word).mem = (patchWord n physical word).mem := by
  unfold patchWord
  induction List.range 8 generalizing m n with
  | nil => exact same
  | cons _ _ ih => apply ih; simp [patchRAM, same]

private theorem launch (c : EntryContext) (e : Entry c) (s : RAMMachine) (w : Nat)
    (ready : Ready c s 54) (output : s.regs.get? .x12 = some c.output)
    (width : s.regs.get? .x14 = some (BitVec.ofNat 64 w)) :
    ∃ t, Prefix s t 3 (launchTrace c) ∧ Ready c t 62 ∧
      t.regs.get? .x13 = s.regs.get? .x13 ∧
      t.regs.get? .x14 = some (BitVec.ofNat 64 w) ∧
      t.regs.get? .x15 = some (wireAddress c.output w) ∧
      t.mem = (patchWord s c.physical (BitVec.ofNat 64 w)).mem ∧ Kept s t := by
  let a := storeThenWord s (addr c 56) c.physical (BitVec.ofNat 64 w)
  have start := stageWidth e ready output width
  let b := writeThen a (addr c 60) .x15 (c.output + 8)
  have atB : Prefix a b 1 [.fetch (addr c 56)] ∧ Ready c b 60 := by
    refine noData e 56 4 start.2 (by decide) (.ITYPE (8, reg 12, reg 15, .ADDI)) rfl .x15 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) (addi15 _ _ ?_)
    simp (config := {decide := true}) [a, storeThenWord, read_put_other, patchWordReg, output]
  let t := writeThen b (addr c 62) .x15 (wireAddress c.output w)
  have atT : Prefix b t 1 [.fetch (addr c 60)] ∧ Ready c t 62 := by
    refine noData e 60 2 atB.2 (by decide) (.RTYPE (reg 14, reg 15, reg 15, .ADD)) rfl .x15 _
      (by simp [ScratchRegister]) (by decide) (fun _ => rfl) ?_
    have data := add15 (put b .nextPC (addr c 62)) (c.output + 8) (BitVec.ofNat 64 w)
      (by simp (config := {decide := true}) [b, writeThen, read_put, read_put_other])
      (by simp (config := {decide := true}) [b, a, writeThen, storeThenWord, read_put_other, patchWordReg, width])
    simpa only [wireAddress, BitVec.ofNat_add, ← BitVec.add_assoc] using data
  refine ⟨t, prefixTrans (prefixTrans start.1 atB.1) atT.1, atT.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [t, b, a, writeThen, storeThenWord, read_put_other, patchWordReg]
  · simp (config := {decide := true}) [t, b, a, writeThen, storeThenWord, read_put_other, patchWordReg, width]
  · simp (config := {decide := true}) [t, writeThen, read_put, read_put_other]
  · exact patchWordMem _ _ _ _ rfl
  · intro r hp hn hx hd hw ht
    simp [t, b, a, setPC, writeThen, storeThenWord, read_put_other, patchWordReg, hp, hn, ht]

private theorem widthRange (v : Address) :
    widthClass v = 1 ∨ widthClass v = 2 ∨ widthClass v = 4 ∨ widthClass v = 8 := by
  unfold widthClass
  repeat' first | split | simp

private def outputState (c : EntryContext) : RAMMachine :=
  let w := widthClass (value c)
  encodeMemory c.physical w (tagged (value c)) (patchWord c.initial c.physical (BitVec.ofNat 64 w))

private theorem long (c : EntryContext) (e : Entry c) (enough : fits (value c) (available c) = true) :
    let w := widthClass (value c)
    ∃ t, final c = .ok (some (classifyTrace c w ++ capacityTrace c ++ launchTrace c ++ encodeTrace c w)) t ∧
      Returned c (outputState c) t 0 := by
  intro w
  have bounds : 0 < w ∧ w ≤ 8 := by
    rcases widthRange (value c) with h|h|h|h <;>
      change 0 < widthClass (value c) ∧ widthClass (value c) ≤ 8 <;> omega
  obtain ⟨s, selected, pre⟩ := chosen c e
  obtain ⟨q, stage, cap⟩ := capacityCheck c e s selected
  rw [enough] at stage
  have out := (stage.regs .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.outputReg
  obtain ⟨r, launchPrefix, ready, data, count, cursor, mem, kept⟩ := launch c e q w stage.ready out stage.width
  have link := ((keptTrans stage.regs kept) .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.link
  obtain ⟨t, go, done⟩ := encodeLoop c e r w bounds.2 (by simpa [show w ≠ 0 by omega] using ready)
    (tagged (value c)) (data.trans stage.data) count cursor link
  refine ⟨t, ?_, ⟨done.code, done.pc, ?_, ?_⟩⟩
  · have full := prefixTrans (prefixTrans (prefixTrans pre cap) launchPrefix) go 0
    have steps : fuel c = (2 + 5 * w) + (3 + (2 + prefixCount w)) := by
      simp only [fuel, prefixCount, enough, if_true]
      change (if w = 1 then 4 else if w = 2 then 9 else if w = 4 then 14 else 15) +
        (7 + 5 * w) = _
      omega
    have zero : (run 0).run t = .ok (some []) t := rfl
    rw [final, steps]
    simpa only [Nat.zero_add, run_bind, zero, run_pure, Option.map_some, List.append_nil] using full
  · exact done.memory.trans (encodeMemory_congr _ _ _ (mem.trans (patchWordMem _ _ _ _ stage.memory)))
  · intro rn hp hn hx hd hw ht
    rw [done.frame rn hp hn hx hd hw ht, encodeRegs, (keptTrans stage.regs kept) rn hp hn hx hd hw ht]
    unfold outputState
    rw [encodeRegs, patchWordReg]

private def postTrace (c : EntryContext) (w : Nat) (enough : Bool) : List Observation :=
  capacityTrace c ++ if enough then launchTrace c ++ encodeTrace c w else finishTrace c false

private theorem expectedRun (c : EntryContext) (e : Entry c) :
    let w := widthClass (value c)
    let enough := fits (value c) (available c)
    ∃ t, final c = .ok (some (classifyTrace c w ++ postTrace c w enough)) t ∧
      Returned c (if enough then outputState c else c.initial) t (if enough then 0 else 1) := by
  dsimp only
  cases h : fits (value c) (available c)
  · simpa [postTrace, List.append_assoc] using short c e h
  · simpa [postTrace, List.append_assoc] using long c e h

private theorem memoryOutside (physical : Address) (s : RAMMachine) (n : Nat) (v : Address) (a : Nat)
    (apart : ∀ i < n, a ≠ (wireAddress physical i).toNat) :
    (encodeMemory physical n v s).mem[a]? = s.mem[a]? := by
  induction n generalizing s v with
  | zero => rfl
  | succ n ih =>
    rw [encodeMemory, ih _ _ (fun i hi => apart i (by omega))]
    exact patchRAM_outside _ _ _ _ (apart n (by omega))

private theorem off_ne (base : Address) {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (ne : a ≠ b) : (base + BitVec.ofNat 64 a).toNat ≠ (base + BitVec.ofNat 64 b).toNat := by
  intro eq
  have ea := BitVec.eq_of_toNat_eq eq
  have same := congrArg (fun p => p - base) ea
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at same
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat same)

private theorem memoryByte (physical : Address) (s : RAMMachine) (v : Address) {n i : Nat}
    (bound : n ≤ 8) (position : i < n) :
    (encodeMemory physical n v s).mem[(wireAddress physical i).toNat]? =
      some (lowByte v (n - 1 - i)).toBitVec := by
  induction n generalizing s v with
  | zero => omega
  | succ n ih =>
    rw [encodeMemory]
    by_cases h : i = n
    · subst i
      have apart : ∀ j < n, (wireAddress physical n).toNat ≠ (wireAddress physical j).toNat := by
        intro j hj
        exact off_ne physical (a := 8 + n) (b := 8 + j) (by omega) (by omega) (by omega)
      rw [memoryOutside _ _ _ _ _ apart]
      simp [lowByte, patchRAM_at]
    · rw [ih _ _ (by omega) (by omega : i < n)]
      rw [show n + 1 - 1 - i = n - i by omega]
      have offset : 8 * (n - i) = 8 + 8 * (n - 1 - i) := by omega
      simp only [lowByte, UInt8.toBitVec_ofBitVec, offset, BitVec.shiftRight_add]

private theorem termination : TerminationGuarantee := by
  intro c entry
  obtain ⟨t, ran, _⟩ := expectedRun c entry
  exact ⟨t, _, ran⟩

private theorem reference : ReferenceGuarantee := by
  intro c e t trace execution
  obtain ⟨u, ran, state⟩ := expectedRun c e
  rw [execution] at ran
  cases ran
  rw [result_cases]
  cases h : fits (value c) (available c)
  · simp only [h, Bool.false_eq_true, if_false] at state ⊢
    exact ⟨state.code, state.memory⟩
  · simp only [h, if_true] at state ⊢
    refine ⟨state.code, ?_, ?_⟩
    · intro i hi
      rw [state.memory, loopBytes_length]
      unfold outputState
      have bound : widthClass (value c) ≤ 8 := by rcases widthRange (value c) with h|h|h|h <;> omega
      rw [memoryOutside _ _ _ _ _ (fun j hj => off_ne c.physical (a := i) (b := 8 + j)
        (by omega) (by omega)
        (by omega))]
      exact patchWord_byte _ _ _ i hi
    · intro i hi
      have pos : i < widthClass (value c) := by simpa only [loopBytes_length] using hi
      rw [state.memory, loopBytes_get _ pos]
      apply memoryByte
      · rcases widthRange (value c) with h|h|h|h <;> omega
      · exact pos

private theorem frame : FrameGuarantee := by
  intro c e t trace execution a apart
  obtain ⟨u, ran, state⟩ := expectedRun c e
  rw [execution] at ran
  cases ran
  rw [state.memory]
  split
  · unfold outputState
    rw [memoryOutside _ _ _ _ _ (fun i hi => apart (8 + i) (by omega))]
    exact patchWord_outside _ _ _ _ (fun i hi => apart i (by omega))
  · rfl

private theorem call : CallGuarantee := by
  intro c e t trace execution
  obtain ⟨u, ran, state⟩ := expectedRun c e
  rw [execution] at ran
  cases ran
  refine ⟨state.pc, ?_⟩
  have same : (outputState c).regs = c.initial.regs := by
    unfold outputState
    rw [encodeRegs, patchWordReg]
  intro r hp hn hx hd hw ht
  rw [state.frame r hp hn hx hd hw ht]
  split <;> simp [same]

private theorem publicTrace : PublicTrace := by
  rintro c d ec ed ⟨base, input, cap, out, target, width, amount⟩
  obtain ⟨t, ran, _⟩ := expectedRun c ec
  obtain ⟨u, ran', _⟩ := expectedRun d ed
  have suffix (n : Nat) : encodeTrace c n = encodeTrace d n := by
    induction n with
    | zero => simp [encodeTrace, finishTrace, base, target]
    | succ n ih => simp [encodeTrace, blockTrace, base, out, ih]
  unfold observations
  rw [ran, ran']
  simp [classifyTrace, postTrace, capacityTrace, launchTrace, finishTrace,
    fits, addr, base, input, cap, out, target, width, amount, suffix]

theorem equal : EqualExpected := by
  exact ⟨reference, termination, reference, reference, reference, reference, frame, frame, frame,
    frame, frame, frame, frame, call, call, frame, call, termination, termination,
    publicTrace, publicTrace, publicTrace, publicTrace, reference, publicTrace,
    call, reference, frame, call⟩

#print axioms equal
#print axioms fetch_at
#print axioms runAt
#print axioms chosen

end Quic.Vput.RISCV64
