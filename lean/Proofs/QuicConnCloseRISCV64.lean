import Proofs.RISCV64ResidentWord
import Expected.QuicConnCloseRISCV64
import Proofs.QuicCloseTimerRISCV64Suffix

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quic.ConnClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (Placement delta advance wordRegs)

private theorem codeEven (e : Entry p c) (off : Nat)
    (even : off % 2 = 0) : Sail.BitVec.access (relativeAddress c.base off) 0 = 0#1 := by
  have h := e.codeAlign
  apply halfword_aligned_of_toNat
  simp only [relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem frameInit (p : Placement) (c : EntryCall) : FrontFrame p c c.timer.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, .refl _⟩

private theorem framePut {s : RAMMachine} (f : FrontFrame p c s)
    {r : Register} (v : RegisterType r) (clobber : clobbered r) : FrontFrame p c (put s r v) := by
  refine ⟨?_, f.2, f.retains⟩
  intro reg kept
  have ne : reg ≠ r := fun h => kept (h.symm ▸ clobber)
  exact (read_put_other _ _ _ _ ne).trans (f.1 reg kept)

private theorem runAt (e : Entry p c) (s after : RAMMachine) (frame : FrontFrame p c s)
    (off : Nat) (inside : off ∈ offsets) (inst : instruction) (dest : BitVec 64)
    (pc : s.regs.get? .PC = some (relativeAddress c.base off))
    (decoded : (encdec_backwards (halfword (off + 2) ++ halfword off)).run s = .ok inst s)
    (effect : (Quic.ConnClose.RISCV64.execute inst).run (put s .nextPC (relativeAddress c.base (off + 4))) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some dest) :
    (retireFetched Quic.ConnClose.RISCV64.execute).run s = .ok true (put after .PC dest) := by
  have facts : ∀ i ∈ offsets, i < bytes.length ∧ i % 2 = 0 ∧ isRVC (halfword i) = false := by decide
  obtain ⟨_, even, kind⟩ := facts off inside
  have fetch := fetch_from_mapping _ _ _ pc (codeEven e off even)
    (e.platform.cpu s frame).1
    (initialFetchGranules_to_fetchGranules (e.platform.fetch s frame off inside))
  simp only [kind, Bool.false_eq_true, if_false] at fetch
  have semantics := retire_base (after := after) Quic.ConnClose.RISCV64.execute _ inst _ dest pc fetch decoded
  rw [show relativeAddress c.base off + 4#64 = relativeAddress c.base (off + 4) from advance _ _ _] at semantics
  exact semantics effect next

private theorem join {base : BitVec 64} {s q t : RAMMachine} {a b : List Event}
    (head : Fetched base s a q) (tail : Fetched base q b t) : Fetched base s (a ++ b) t := by
  induction head with
  | done => exact tail
  | next evt step rest ih => exact .next evt step (ih tail)

open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled)

private def r (n : BitVec 5) : regidx := .Regidx n

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (0 + 2) ++ halfword 0)).run s = .ok (.LOAD (8, r 10, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (4 + 2) ++ halfword 4)).run s = .ok (.ITYPE (3, r 0, r 6, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (8 + 2) ++ halfword 8)).run s = .ok (.BTYPE (52, r 6, r 5, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (12 + 2) ++ halfword 12)).run s = .ok (.LOAD (0, r 12, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (16 + 2) ++ halfword 16)).run s = .ok (.STORE (80, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (20 + 2) ++ halfword 20)).run s = .ok (.LOAD (88, r 10, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode24 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (24 + 2) ++ halfword 24)).run s = .ok (.BTYPE (12, r 0, r 5, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode28 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (28 + 2) ++ halfword 28)).run s = .ok (.LOAD (0, r 13, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (32 + 2) ++ halfword 32)).run s = .ok (.STORE (88, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode36 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (36 + 2) ++ halfword 36)).run s = .ok (.ITYPE (3, r 0, r 5, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode40 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (40 + 2) ++ halfword 40)).run s = .ok (.STORE (8, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode44 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (44 + 2) ++ halfword 44)).run s = .ok (.LOAD (72, r 10, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode48 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (48 + 2) ++ halfword 48)).run s = .ok (.ITYPE (516, r 5, r 5, .ORI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode52 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (52 + 2) ++ halfword 52)).run s = .ok (.STORE (72, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode56 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (56 + 2) ++ halfword 56)).run s = .ok (.JAL (168, r 0)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode60 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (60 + 2) ++ halfword 60)).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode64 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (64 + 2) ++ halfword 64)).run s = .ok (.JALR (0, r 1, r 0)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

open Quic.CloseTimer.RISCV64 (owns view executeLoad add_immediate run_store_word executeBranch branchCond wordMem)

private def stage (c : EntryCall) (s : RAMMachine) (i : Nat) : RAMMachine :=
  put s .nextPC (relativeAddress c.base (i + 4))

private def stepped (c : EntryCall) (s : RAMMachine) (i : Nat)
    (modify : RAMMachine → RAMMachine) : RAMMachine :=
  put (modify (stage c s i)) .PC (relativeAddress c.base (i + 4))

private theorem staged (f : FrontFrame p c s) (i : Nat) : FrontFrame p c (stage c s i) :=
  framePut f _ (by simp [clobbered])

private theorem frameWrite (e : Entry p c) (f : FrontFrame p c s)
    (a v : BitVec 64) (h : a ∈ writeLocations c) : FrontFrame p c (patchWord s (p.physical a) v) := by
  refine ⟨fun reg kept => ?_, ?_, f.retains.trans (.patchWordRAM s _ _)⟩
  · exact (congrArg (·.get? reg) (wordRegs s _ _)).trans (f.1 reg kept)
  · intro i outside
    refine (patchWord_outside s _ v i ?_).trans (f.2 i outside)
    intro j hj eq
    exact outside a h
      ⟨j, hj, (congrArg BitVec.toNat (e.contiguous a h j hj)).trans eq.symm⟩

private theorem wordRead (e : Entry p c) (f : FrontFrame p c s) (rs : regidx)
    (pointer loc : BitVec 64) (imm : BitVec 12)
    (which : loc ∈ readLocations c) (aligned : loc.toNat % 8 = 0)
    (locEq : pointer + sign_extend (m := 64) imm = loc)
    (source : (rX_bits rs).run s = .ok pointer s) :
    (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) loc 8)) s := by
  have lease := e.platform.store s f (c.timer.conn + stateOffset) (by simp [writeLocations])
  obtain ⟨status, atStatus, mprv⟩ := lease.mstatus
  obtain ⟨mode, modeEq⟩ := e.platform.userMode s f
  obtain ⟨ram, unm⟩ := e.platform.read s f loc which
  rw [← locEq] at ram unm aligned ⊢
  exact registerWordRead rs source unm status mode atStatus mprv lease.user modeEq ram aligned

private theorem readAt (e : Entry p c) (f : FrontFrame p c s) (i : Nat) (inside : i ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (rs rd : regidx) (imm : BitVec 12) (loc pointer v : BitVec 64)
    (locEq : pointer + sign_extend (m := 64) imm = loc)
    (which : loc ∈ readLocations c) (aligned : loc.toNat % 8 = 0)
    (value : mappedBytes (view p s) loc 8 = v)
    (source : (rX_bits rs).run (stage c s i) = .ok pointer (stage c s i))
    (write : (wX_bits rd v).run (stage c s i) = .ok () (put (stage c s i) .x5 v))
    (decoded : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (.LOAD (imm, rs, rd, false, 8)) s)
    (obs : observe c.base s = some evt) :
    Fetched c.base s [evt] (stepped c s i (fun q => put q .x5 v)) := by
  let st := stage c s i
  have read := wordRead e (staged f i) rs pointer loc imm which aligned locEq source
  rw [(Quic.CloseTimer.RISCV64.mappedMemEq p st s loc rfl).trans value] at read
  have effect := executeLoad st _ rs rd imm v read write
  have next : (put st .x5 v).regs.get? .nextPC = some (relativeAddress c.base (i + 4)) :=
    (read_put_other _ .x5 .nextPC _ (by decide)).trans (read_put _ _ _)
  exact .next obs (runAt e s _ f i inside _ _ pc decoded effect next) (.done _)

private theorem writeAt (e : Entry p c) (f : FrontFrame p c s) (i : Nat) (inside : i ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (rs rd : regidx) (imm : BitVec 12) (loc pointer v : BitVec 64)
    (locEq : pointer + sign_extend (m := 64) imm = loc)
    (which : loc ∈ writeLocations c) (aligned : loc.toNat % 8 = 0)
    (source : (rX_bits rs).run (stage c s i) = .ok pointer (stage c s i))
    (data : (rX_bits rd).run (stage c s i) = .ok v (stage c s i))
    (decoded : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (.STORE (imm, rd, rs, 8)) s)
    (obs : observe c.base s = some evt) :
    Fetched c.base s [evt] (stepped c s i (fun q => patchWord q (p.physical loc) v)) := by
  let st := stage c s i
  have ram := e.platform.store st (staged f i) loc which
  have effect := run_store_word rd imm ram aligned rs source locEq data
  have next : (patchWord st (p.physical loc) v).regs.get? .nextPC =
      some (relativeAddress c.base (i + 4)) :=
    (congrArg (·.get? .nextPC) (wordRegs st _ _)).trans (read_put _ _ _)
  exact .next obs (runAt e s _ f i inside _ _ pc decoded effect next) (.done _)

private theorem regAt (e : Entry p c) (f : FrontFrame p c s) (i : Nat) (inside : i ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (reg : Register) (v : RegisterType reg) (notNext : Register.nextPC ≠ reg)
    (inst : instruction)
    (decoded : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s = .ok inst s)
    (effect : (Quic.ConnClose.RISCV64.execute inst).run (stage c s i) =
      .ok (.Retire_Success ()) (put (stage c s i) reg v))
    (obs : observe c.base s = some evt) :
    Fetched c.base s [evt] (stepped c s i (fun q => put q reg v)) := by
  have next : (put (stage c s i) reg v).regs.get? .nextPC =
      some (relativeAddress c.base (i + 4)) :=
    (read_put_other _ reg .nextPC _ notNext).trans (read_put _ _ _)
  exact .next obs (runAt e s _ f i inside _ _ pc decoded effect next) (.done _)

private theorem observeAt (c : EntryCall) (s : RAMMachine) (i : Nat) (bound : i < 2^64)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) :
    observe c.base s =
      match i with
      | 0 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, some (conn + stateOffset, 8), none)
      | 12 => (s.regs.get? .x12).bind fun error => some (relativeAddress c.base i, some (error, 8), none)
      | 16 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, none, some (conn + errorOffset, 8))
      | 20 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, some (conn + reasonOffset, 8), none)
      | 28 => (s.regs.get? .x13).bind fun reason => some (relativeAddress c.base i, some (reason, 8), none)
      | 32 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, none, some (conn + reasonOffset, 8))
      | 40 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, none, some (conn + stateOffset, 8))
      | 44 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, some (conn + flagsOffset, 8), none)
      | 52 => (s.regs.get? .x10).bind fun conn => some (relativeAddress c.base i, none, some (conn + flagsOffset, 8))
      | _ => some (plain c.base i) := by
  unfold observe
  simp only [pc, bind, Option.bind_some, delta c.base i bound]
  split <;> (try rfl) <;> simp_all [plain]

private theorem afterReg (f : FrontFrame p c s) (i : Nat) (r : Register)
    (v : RegisterType r) (changeReg : clobbered r) :
    FrontFrame p c (stepped c s i (fun q => put q r v)) :=
  framePut (framePut (staged f i) v changeReg) _ (by simp [clobbered])

private theorem afterWrite (e : Entry p c) (f : FrontFrame p c s) (i : Nat)
    (a v : BitVec 64) (which : a ∈ writeLocations c) :
    FrontFrame p c (stepped c s i (fun q => patchWord q (p.physical a) v)) :=
  framePut (frameWrite e (staged f i) a v which) _ (by simp [clobbered])

private theorem regUnchanged (reg : Register) (h : reg ≠ .PC) (h' : reg ≠ .nextPC)
    (s : RAMMachine) (c : EntryCall) (i : Nat) (q : RAMMachine → RAMMachine)
    (keep : ∀ m, (q m).regs.get? reg = m.regs.get? reg) :
    (stepped c s i q).regs.get? reg = s.regs.get? reg :=
  (read_put_other _ .PC reg _ h).trans ((keep _).trans (read_put_other _ .nextPC reg _ h'))

private theorem putPut (s : RAMMachine) (r : Register) (a b : RegisterType r) :
    put (put s r a) r b = put s r b := by
  have h : (s.regs.insert r a).insert r b = s.regs.insert r b := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases eq : k = r
    · subst k
      simp
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm eq]
  unfold put
  simp only [h]

private theorem branching (e : Entry p c) (f : FrontFrame p c s) (i target : Nat)
    (inside : i ∈ offsets) (even : target % 2 = 0)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (imm : BitVec 13) (off : relativeAddress c.base i + sign_extend (m := 64) imm = relativeAddress c.base target)
    (op : bop) (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (lhs rhs : BitVec 64) (rs rs' : regidx)
    (x : (rX_bits rs).run (stage c s i) = .ok lhs (stage c s i))
    (y : (rX_bits rs').run (stage c s i) = .ok rhs (stage c s i))
    (decoded : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (.BTYPE (imm, rs', rs, op)) s)
    (obs : observe c.base s = some evt) :
    let dest := relativeAddress c.base (if branchCond lhs rhs op then target else i + 4)
    Fetched c.base s [evt] (put (put s .nextPC dest) .PC dest) := by
  let st := stage c s i
  have atPC : st.regs.get? .PC = some (relativeAddress c.base i) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans pc
  have zca := (e.platform.cpu st (staged f i)).1
  have align : Sail.BitVec.access (relativeAddress c.base i + sign_extend (m := 64) imm) 0 = 0#1 :=
    by rw [off]; exact codeEven e target even
  have effect := executeBranch st (relativeAddress c.base i) imm rs rs' lhs rhs atPC x y align zca op which
  rw [off] at effect
  by_cases taken : branchCond lhs rhs op = true
  · simp only [taken, if_true] at effect ⊢
    have next := read_put st .nextPC (relativeAddress c.base target)
    have step := runAt e s _ f i inside _ _ pc decoded effect next
    have override : put st .nextPC (relativeAddress c.base target) =
        put s .nextPC (relativeAddress c.base target) := by
      exact putPut _ _ _ _
    rw [override] at step
    exact .next obs step (.done _)
  · simp only [taken, if_false] at effect ⊢
    exact .next obs (runAt e s _ f i inside _ _ pc decoded effect (read_put _ _ _)) (.done _)

private theorem read5 (s : RAMMachine) (v : BitVec 64) (h : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v h]

private theorem read6 (s : RAMMachine) (v : BitVec 64) (h : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v h]

private theorem read10 (s : RAMMachine) (v : BitVec 64) (h : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v h]

private theorem read12 (s : RAMMachine) (v : BitVec 64) (h : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v h]

private theorem read13 (s : RAMMachine) (v : BitVec 64) (h : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v h]

private theorem atStage {reg : Register} {v : RegisterType reg} (h : s.regs.get? reg = some v) (diff : reg ≠ .nextPC) :
    (stage c s i).regs.get? reg = some v :=
  (read_put_other _ .nextPC reg _ diff).trans h

private theorem connAligned (e : Entry p c) (i : Nat) (h : i % 8 = 0) :
    (relativeAddress c.timer.conn i).toNat % 8 = 0 := by
  have aligned := e.connAlign
  simp only [relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem branchedFrame (f : FrontFrame p c s) (dest : BitVec 64) :
    FrontFrame p c (put (put s .nextPC dest) .PC dest) :=
  framePut (r := .PC) (framePut (r := .nextPC) f dest (by simp [clobbered])) dest (by simp [clobbered])

private theorem returned (e : Entry p c) (f : FrontFrame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base 64)) :
    Fetched c.base s [plain c.base 64] (put (put s .nextPC c.timer.returnPC) .PC c.timer.returnPC) := by
  let st := stage c s 64
  obtain ⟨zca, noLanding⟩ := e.platform.cpu st (staged f 64)
  have link : st.regs.get? .x1 = some c.timer.returnPC :=
    atStage ((f.1 .x1 (by simp [clobbered])).trans e.link) (by decide)
  have effect := run_link_return st c.timer.returnPC (relativeAddress c.base 68) link
    (read_put _ _ _) e.returnAlign zca noLanding
  have step := runAt e s _ f 64 (by decide) _ c.timer.returnPC pc
    (decode64 _ (e.platform.cpu s f).2) effect (read_put _ _ _)
  rw [show put st .nextPC c.timer.returnPC = put s .nextPC c.timer.returnPC from putPut _ _ _ _] at step
  exact .next (observeAt _ _ 64 (by decide) pc) step (.done _)

private theorem tailJump (e : Entry p c) (f : FrontFrame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base 56)) :
    Fetched c.base s [plain c.base 56] (put (put s .nextPC c.timer.base) .PC c.timer.base) := by
  let st := stage c s 56
  have fromPC : st.regs.get? .PC = some (relativeAddress c.base 56) := atStage pc (by decide)
  have sum : relativeAddress c.base 56 + sign_extend (m := 64) (168 : BitVec 21) = relativeAddress c.base 224 :=
    advance _ _ _
  have baseEq : relativeAddress c.base 224 = c.timer.base := by
    unfold relativeAddress EntryCall.base timerDistance
    bv_omega
  have target := sum.trans baseEq
  have aligned : Sail.BitVec.access c.timer.base 0 = 0#1 := by
    rw [← baseEq]
    exact codeEven e 224 (by decide)
  have jump := permit_jump st c.timer.base aligned (e.platform.cpu st (staged f 56)).1
  have next : (get_next_pc ()).run st = .ok (relativeAddress c.base 60) st :=
    run_read st .nextPC _ (read_put _ _ _)
  have effect : (execute_JAL (168 : BitVec 21) (r 0)).run st = .ok (.Retire_Success ()) (put st .nextPC c.timer.base) := by
    have notWritten (q : RAMMachine) : (wX_bits (r 0) (relativeAddress c.base 60)).run q = .ok () q := rfl
    simp only [execute_JAL, run_bind, run_pure, next, run_read st .PC _ fromPC, target, jump, notWritten]
  have step := runAt e s _ f 56 (by decide) _ c.timer.base pc
    (decode56 _ (e.platform.cpu s f).2) effect (read_put _ _ _)
  rw [show put st .nextPC c.timer.base = put s .nextPC c.timer.base from putPut _ _ _ _] at step
  exact .next (observeAt _ _ 56 (by decide) pc) step (.done _)

private theorem addZero (e : Entry p c) (f : FrontFrame p c s) (i : Nat) (inside : i ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (dst : regidx) (imm : BitVec 12) (reg : Register) (val : RegisterType reg) (hne : Register.nextPC ≠ reg)
    (dec : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (.ITYPE (imm, r 0, dst, .ADDI)) s)
    (effect : (wX_bits dst (0 + imm.signExtend 64)).run (stage c s i) =
      .ok () (put (stage c s i) reg val))
    (obs : observe c.base s = some evt) :
    Fetched c.base s [evt] (stepped c s i (fun q => put q reg val)) :=
  regAt e f i inside pc reg val hne _ dec (add_immediate imm (r 0) dst 0 rfl effect) obs

private theorem regLogic (e : Entry p c) (f : FrontFrame p c s)
    (i : Nat) (inside : i ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (op : iop) (supported : op = .ORI ∨ op = .ANDI) (imm : BitVec 12) (value : BitVec 64)
    (h : s.regs.get? .x5 = some value)
    (dec : (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (.ITYPE (imm, r 5, r 5, op)) s)
    (obs : observe c.base s = some evt) :
    let out := match op with
      | .ORI => value ||| imm.signExtend 64
      | _ => value &&& imm.signExtend 64
    Fetched c.base s [evt] (stepped c s i (fun q => put q .x5 out)) := by
  have rd := read5 (stage c s i) value (atStage h (by decide))
  rcases supported with rfl | rfl
  all_goals
    apply regAt e f i inside pc .x5 _ (by decide) _ dec _ obs
    simp only [execute, execute_ITYPE, run_bind, run_pure, rd]
    rfl

private def moved (c : EntryCall) (s : RAMMachine) (i : Nat) : RAMMachine :=
  put (put s .nextPC (relativeAddress c.base i)) .PC (relativeAddress c.base i)

private theorem atMoved {reg : Register} {v : RegisterType reg} (h : s.regs.get? reg = some v)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (moved c s i).regs.get? reg = some v :=
  (read_put_other _ .PC reg _ pc).trans ((read_put_other _ .nextPC reg _ next).trans h)

private theorem firstTests (e : Entry p c) :
    ∃ t, Fetched c.base c.timer.initial
      [(relativeAddress c.base 0, some (c.timer.conn + stateOffset, 8), none),
       plain c.base 4, plain c.base 8] t ∧
      FrontFrame p c t ∧ t.mem = c.timer.initial.mem ∧
      t.regs.get? .x10 = some c.timer.conn ∧ t.regs.get? .x5 = some (lifecycle p c) ∧
      t.regs.get? .PC = some (relativeAddress c.base (if 3 ≤ (lifecycle p c).toNat then 60 else 12)) := by
  let s := c.timer.initial
  let n := lifecycle p c
  have fs := frameInit p c
  have initialPC : s.regs.get? .PC = some (relativeAddress c.base 0) := by
    simpa [relativeAddress] using e.pc
  let q4 := stepped c s 0 (fun q => put q .x5 n)
  have p04 : Fetched c.base s [(relativeAddress c.base 0, some (c.timer.conn + stateOffset, 8), none)] q4 := by
    apply readAt e fs 0 (by decide) initialPC (r 10) (r 5) 8 (c.timer.conn + stateOffset) c.timer.conn n
      rfl (by simp [readLocations]) (connAligned e 8 (by decide)) rfl
      (read10 _ _ (atStage e.conn (by decide))) rfl (decode0 _ (e.platform.cpu s fs).2)
    rw [observeAt c s 0 (by decide) initialPC, e.conn]
    rfl
  have fq4 : FrontFrame p c q4 := afterReg fs 0 .x5 n (by simp [clobbered])
  have pc4 : q4.regs.get? .PC = some (relativeAddress c.base 4) := read_put _ _ _
  have q4v : q4.regs.get? .x5 = some n :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  let q8 := stepped c q4 4 (fun q => put q .x6 3)
  have p48 : Fetched c.base q4 [plain c.base 4] q8 :=
    addZero e fq4 4 (by decide) pc4 (r 6) 3 .x6 3 (by decide)
      (decode4 _ (e.platform.cpu q4 fq4).2) rfl (observeAt _ _ 4 (by decide) pc4)
  have fq8 : FrontFrame p c q8 := afterReg fq4 4 .x6 3 (by simp [clobbered])
  have pc8 : q8.regs.get? .PC = some (relativeAddress c.base 8) := read_put _ _ _
  have q8v : q8.regs.get? .x5 = some n :=
    (regUnchanged .x5 (by decide) (by decide) q4 c 4 _ (fun _ => read_put_other _ _ _ _ (by decide))).trans q4v
  have q8d : q8.regs.get? .x6 = some 3 :=
    (read_put_other _ .PC .x6 _ (by decide)).trans (read_put _ _ _)
  have q8c : q8.regs.get? .x10 = some c.timer.conn :=
    (regUnchanged .x10 (by decide) (by decide) q4 c 4 _ (fun _ => read_put_other _ _ _ _ (by decide))).trans
      ((regUnchanged .x10 (by decide) (by decide) s c 0 _ (fun _ => read_put_other _ _ _ _ (by decide))).trans e.conn)
  let i := if 3 ≤ n.toNat then 60 else 12
  let t := moved c q8 i
  have branch := branching e fq8 8 60 (by decide) (by decide) pc8 52
    (show relativeAddress c.base 8 + sign_extend (m := 64) (52 : BitVec 13) = relativeAddress c.base 60 from advance _ _ _)
    .BGEU (by simp) n 3 (r 5) (r 6) (read5 _ _ (atStage q8v (by decide)))
    (read6 _ _ (atStage q8d (by decide))) (decode8 _ (e.platform.cpu q8 fq8).2)
    (observeAt _ _ 8 (by decide) pc8)
  have q8t : Fetched c.base q8 [plain c.base 8] t := by
    simpa [t, moved, i, branchCond] using branch
  exact ⟨t, join p04 (join p48 q8t), branchedFrame fq8 _, rfl,
    atMoved q8c (by decide) (by decide), atMoved q8v (by decide) (by decide), read_put _ _ _⟩

private theorem noChange (e : Entry p c) (f : FrontFrame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base 60)) :
    ∃ t, Fetched c.base s [plain c.base 60, plain c.base 64] t ∧ FrontFrame p c t ∧
      t.regs.get? .PC = some c.timer.returnPC ∧ t.regs.get? .x10 = some 0 ∧ t.mem = s.mem := by
  let q := stepped c s 60 (fun q => put q .x10 0)
  have qr : q.regs.get? .PC = some (relativeAddress c.base 64) := read_put _ _ _
  have fq : FrontFrame p c q := afterReg f 60 .x10 0 (by simp [clobbered])
  have pq : Fetched c.base s [plain c.base 60] q :=
    addZero e f 60 (by decide) pc (r 10) 0 .x10 0 (by decide)
      (decode60 _ (e.platform.cpu s f).2) rfl (observeAt _ _ 60 (by decide) pc)
  have qf := returned e fq qr
  have zero : q.regs.get? .x10 = some 0 :=
    (read_put_other _ .PC .x10 _ (by decide)).trans (read_put _ _ _)
  exact ⟨_, join pq qf, branchedFrame fq _, read_put _ _ _,
    (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans zero), rfl⟩

private def errorWord (p : Placement) (c : EntryCall) : BitVec 64 :=
  mappedBytes (view p c.timer.initial) c.error 8

private def errorWrite (p : Placement) (c : EntryCall) (s : RAMMachine) : RAMMachine :=
  patchWord s (p.physical (c.timer.conn + errorOffset)) (errorWord p c)

private def reasonWord (p : Placement) (c : EntryCall) : BitVec 64 :=
  mappedBytes (view p c.timer.initial) c.reason 8

private def beforeCommit (p : Placement) (c : EntryCall) : RAMMachine :=
  let m := errorWrite p c c.timer.initial
  if priorReason p c = 0 then
    patchWord m (p.physical (c.timer.conn + reasonOffset)) (reasonWord p c)
  else m

private def reasonTrace (p : Placement) (c : EntryCall) : List Event :=
  if priorReason p c = 0 then
    [(relativeAddress c.base 28, some (c.reason, 8), none),
     (relativeAddress c.base 32, none, some (c.timer.conn + reasonOffset, 8))]
  else []

private def recordTrace (p : Placement) (c : EntryCall) : List Event :=
  [(relativeAddress c.base 12, some (c.error, 8), none),
   (relativeAddress c.base 16, none, some (c.timer.conn + errorOffset, 8)),
   (relativeAddress c.base 20, some (c.timer.conn + reasonOffset, 8), none), plain c.base 24] ++
   reasonTrace p c

private theorem connAfterStore (c : EntryCall) (s : RAMMachine) (i : Nat) (a v : BitVec 64)
    (h : s.regs.get? .x10 = some c.timer.conn) :
    (stepped c s i (fun q => patchWord q a v)).regs.get? .x10 = some c.timer.conn :=
  (regUnchanged .x10 (by decide) (by decide) s c i _ (fun q => congrArg (·.get? .x10) (wordRegs q a v))).trans h

private theorem keep10 (c : EntryCall) (s : RAMMachine) (i : Nat) (reg : Register) (v : RegisterType reg)
    (ne : Register.x10 ≠ reg) (h : s.regs.get? .x10 = some c.timer.conn) :
    (stepped c s i (fun q => put q reg v)).regs.get? .x10 = some c.timer.conn :=
  (regUnchanged .x10 (by decide) (by decide) s c i _ (fun q => read_put_other q reg .x10 v ne)).trans h

private theorem readOther (e : Entry p c) (s : RAMMachine) (a b v : BitVec 64)
    (read : a ∈ readLocations c) (written : b ∈ writeLocations c) (different : a ≠ b) :
    mappedBytes (view p (patchWord s (p.physical b) v)) a 8 = mappedBytes (view p s) a 8 := by
  apply Quic.CloseTimer.RISCV64.mappedCongr
  intro i hi
  have same := patchWord_outside s (p.physical b) v (p.physical (relativeAddress a i)).toNat (by
    intro j hj eq
    exact e.readSeparate a read b written different i hi
      ⟨j, hj, (congrArg BitVec.toNat (e.contiguous b written j hj)).trans eq.symm⟩)
  exact congrArg (·.getD 0) same

private theorem recordClose (e : Entry p c) (f : FrontFrame p c s)
    (orig : s.mem = c.timer.initial.mem) (conn : s.regs.get? .x10 = some c.timer.conn)
    (pc : s.regs.get? .PC = some (relativeAddress c.base 12)) :
    ∃ t, Fetched c.base s (recordTrace p c) t ∧
      FrontFrame p c t ∧ t.mem = (beforeCommit p c).mem ∧
      t.regs.get? .x10 = some c.timer.conn ∧ t.regs.get? .PC = some (relativeAddress c.base 36) := by
  let errorLoc := c.timer.conn + errorOffset
  let reasonLoc := c.timer.conn + reasonOffset
  have writtenError : errorLoc ∈ writeLocations c := by simp [errorLoc, writeLocations]
  have readReason : reasonLoc ∈ readLocations c := by simp [reasonLoc, readLocations]
  have writtenReason : reasonLoc ∈ writeLocations c := by simp [reasonLoc, writeLocations]
  have error := (f.1 .x12 (by simp [clobbered])).trans e.error
  let q16 := stepped c s 12 (fun q => put q .x5 (errorWord p c))
  have p1216 : Fetched c.base s [(relativeAddress c.base 12, some (c.error, 8), none)] q16 := by
    apply readAt e f 12 (by decide) pc (r 12) (r 5) 0 c.error c.error (errorWord p c)
      (BitVec.add_zero _) (by simp [readLocations]) e.errorAlign
      (Quic.CloseTimer.RISCV64.mappedMemEq p s c.timer.initial _ orig)
      (read12 _ _ (atStage error (by decide))) rfl (decode12 _ (e.platform.cpu s f).2)
    rw [observeAt c s 12 (by decide) pc, error]
    rfl
  have fq16 : FrontFrame p c q16 := afterReg f 12 .x5 (errorWord p c) (by simp [clobbered])
  have pc16 : q16.regs.get? .PC = some (relativeAddress c.base 16) := read_put _ _ _
  have q16v : q16.regs.get? .x5 = some (errorWord p c) :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  have q16c : q16.regs.get? .x10 = some c.timer.conn := keep10 c s 12 .x5 (errorWord p c) (by decide) conn
  let q20 := stepped c q16 16 (errorWrite p c)
  have p1620 : Fetched c.base q16 [(relativeAddress c.base 16, none, some (errorLoc, 8))] q20 := by
    apply writeAt e fq16 16 (by decide) pc16 (r 10) (r 5) 80 errorLoc c.timer.conn
      (errorWord p c) rfl writtenError (connAligned e 80 (by decide))
      (read10 _ _ (atStage q16c (by decide))) (read5 _ _ (atStage q16v (by decide)))
      (decode16 _ (e.platform.cpu q16 fq16).2)
    rw [observeAt c q16 16 (by decide) pc16, q16c]
    rfl
  have fq20 : FrontFrame p c q20 := afterWrite e fq16 16 errorLoc (errorWord p c) writtenError
  have pc20 : q20.regs.get? .PC = some (relativeAddress c.base 20) := read_put _ _ _
  have q20c : q20.regs.get? .x10 = some c.timer.conn := connAfterStore c q16 16 (p.physical errorLoc) (errorWord p c) q16c
  have errorMem : q20.mem = (errorWrite p c c.timer.initial).mem :=
    wordMem (stage c q16 16) c.timer.initial (p.physical errorLoc) (errorWord p c) orig
  have reasonBefore : mappedBytes (view p q20) reasonLoc 8 = priorReason p c := by
    rw [Quic.CloseTimer.RISCV64.mappedMemEq p q20 (errorWrite p c c.timer.initial) reasonLoc errorMem]
    exact readOther e c.timer.initial reasonLoc errorLoc (errorWord p c) readReason writtenError
      (by unfold reasonLoc errorLoc reasonOffset errorOffset; bv_omega)
  let q24 := stepped c q20 20 (fun q => put q .x5 (priorReason p c))
  have p2024 : Fetched c.base q20 [(relativeAddress c.base 20, some (reasonLoc, 8), none)] q24 := by
    apply readAt e fq20 20 (by decide) pc20 (r 10) (r 5) 88 reasonLoc c.timer.conn (priorReason p c)
      rfl readReason (connAligned e 88 (by decide)) reasonBefore
      (read10 _ _ (atStage q20c (by decide))) rfl (decode20 _ (e.platform.cpu q20 fq20).2)
    rw [observeAt c q20 20 (by decide) pc20, q20c]
    rfl
  have fq24 : FrontFrame p c q24 := afterReg fq20 20 .x5 (priorReason p c) (by simp [clobbered])
  have pc24 : q24.regs.get? .PC = some (relativeAddress c.base 24) := read_put _ _ _
  have q24v : q24.regs.get? .x5 = some (priorReason p c) :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  have q24c : q24.regs.get? .x10 = some c.timer.conn := keep10 c q20 20 .x5 (priorReason p c) (by decide) q20c
  have branch := branching e fq24 24 36 (by decide) (by decide) pc24 12
    (show relativeAddress c.base 24 + sign_extend (m := 64) (12 : BitVec 13) =
      relativeAddress c.base 36 from advance _ _ _)
    .BNE (by simp) (priorReason p c) 0 (r 5) (r 0)
    (read5 _ _ (atStage q24v (by decide))) rfl (decode24 _ (e.platform.cpu q24 fq24).2)
    (observeAt _ _ 24 (by decide) pc24)
  have first := join p1216 (join p1620 p2024)
  by_cases zero : priorReason p c = 0#64
  · let q28 := moved c q24 28
    have p2428 : Fetched c.base q24 [plain c.base 24] q28 := by
      simpa [q28, moved, branchCond, zero] using branch
    have fq28 : FrontFrame p c q28 := branchedFrame fq24 (relativeAddress c.base 28)
    have pc28 : q28.regs.get? .PC = some (relativeAddress c.base 28) := read_put _ _ _
    have q28r := (fq28.1 .x13 (by simp [clobbered])).trans e.reason
    have q28c : q28.regs.get? .x10 = some c.timer.conn := atMoved q24c (by decide) (by decide) (c := c) (i := 28)
    have reasonInput : mappedBytes (view p q28) c.reason 8 = reasonWord p c := by
      rw [Quic.CloseTimer.RISCV64.mappedMemEq p q28 (errorWrite p c c.timer.initial) c.reason errorMem]
      exact readOther e c.timer.initial c.reason errorLoc (errorWord p c)
        (by simp [readLocations]) writtenError e.reasonError
    let q32 := stepped c q28 28 (fun q => put q .x5 (reasonWord p c))
    have p2832 : Fetched c.base q28 [(relativeAddress c.base 28, some (c.reason, 8), none)] q32 := by
      apply readAt e fq28 28 (by decide) pc28 (r 13) (r 5) 0 c.reason c.reason (reasonWord p c)
        (BitVec.add_zero _) (by simp [readLocations]) e.reasonAlign reasonInput
        (read13 _ _ (atStage q28r (by decide))) rfl (decode28 _ (e.platform.cpu q28 fq28).2)
      rw [observeAt c q28 28 (by decide) pc28, q28r]
      rfl
    have fq32 : FrontFrame p c q32 := afterReg fq28 28 .x5 (reasonWord p c) (by simp [clobbered])
    have pc32 : q32.regs.get? .PC = some (relativeAddress c.base 32) := read_put _ _ _
    have q32c : q32.regs.get? .x10 = some c.timer.conn := keep10 c q28 28 .x5 (reasonWord p c) (by decide) q28c
    have q32v : q32.regs.get? .x5 = some (reasonWord p c) :=
      (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
    let q36 := stepped c q32 32 (fun q => patchWord q (p.physical reasonLoc) (reasonWord p c))
    have p3236 : Fetched c.base q32 [(relativeAddress c.base 32, none, some (reasonLoc, 8))] q36 := by
      apply writeAt e fq32 32 (by decide) pc32 (r 10) (r 5) 88 reasonLoc c.timer.conn (reasonWord p c)
        rfl writtenReason (connAligned e 88 (by decide))
        (read10 _ _ (atStage q32c (by decide))) (read5 _ _ (atStage q32v (by decide)))
        (decode32 _ (e.platform.cpu q32 fq32).2)
      rw [observeAt c q32 32 (by decide) pc32, q32c]
      rfl
    refine ⟨q36, ?_, afterWrite e fq32 32 reasonLoc (reasonWord p c) writtenReason, ?_,
      connAfterStore c q32 32 _ _ q32c, read_put _ _ _⟩
    · simpa [recordTrace, reasonTrace, zero] using join first (join p2428 (join p2832 p3236))
    · simpa [beforeCommit, zero] using
        wordMem (stage c q32 32) (errorWrite p c c.timer.initial) (p.physical reasonLoc) (reasonWord p c) errorMem
  · have p2436 : Fetched c.base q24 [plain c.base 24] (moved c q24 36) := by
      simpa [moved, branchCond, zero] using branch
    refine ⟨_, ?_, branchedFrame fq24 _, ?_, atMoved q24c (by decide) (by decide), read_put _ _ _⟩
    · simpa [recordTrace, reasonTrace, zero] using join first p2436
    · simpa [beforeCommit, zero] using errorMem

private def tailTrace (c : EntryCall) : List Event :=
  [plain c.base 36, (relativeAddress c.base 40, none, some (c.timer.conn + stateOffset, 8)),
   (relativeAddress c.base 44, some (c.timer.conn + flagsOffset, 8), none), plain c.base 48,
   (relativeAddress c.base 52, none, some (c.timer.conn + flagsOffset, 8)), plain c.base 56]

private theorem commitStores (p : Placement) (c : EntryCall) :
    patchWord (patchWord (beforeCommit p c) (p.physical (c.timer.conn + stateOffset)) 3)
      (p.physical (c.timer.conn + flagsOffset)) (flags p c ||| 516) = prefixMemory p c := by
  unfold prefixMemory prefixStores beforeCommit errorWrite errorWord reasonWord
  split <;> simp_all

private theorem commitClose (e : Entry p c) (f : FrontFrame p c s)
    (mem : s.mem = (beforeCommit p c).mem) (conn : s.regs.get? .x10 = some c.timer.conn)
    (pc : s.regs.get? .PC = some (relativeAddress c.base 36)) :
    ∃ t, Fetched c.base s (tailTrace c) t ∧ FrontFrame p c t ∧
      t.regs.get? .PC = some c.timer.base ∧ t.regs.get? .x10 = some c.timer.conn ∧
      t.mem = (prefixMemory p c).mem := by
  let q40 := stepped c s 36 (fun q => put q .x5 3)
  have p3640 : Fetched c.base s [plain c.base 36] q40 :=
    addZero e f 36 (by decide) pc (r 5) 3 .x5 3 (by decide)
      (decode36 _ (e.platform.cpu s f).2) rfl (observeAt _ _ 36 (by decide) pc)
  have fq40 : FrontFrame p c q40 := afterReg f 36 .x5 3 (by simp [clobbered])
  have pc40 : q40.regs.get? .PC = some (relativeAddress c.base 40) := read_put _ _ _
  have q40d : q40.regs.get? .x5 = some 3 :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  have q40c : q40.regs.get? .x10 = some c.timer.conn := keep10 c s 36 .x5 3 (by decide) conn
  let stateLoc := c.timer.conn + stateOffset
  let flagLoc := c.timer.conn + flagsOffset
  let errorLoc := c.timer.conn + errorOffset
  have aState : stateLoc ∈ writeLocations c := by simp [stateLoc, writeLocations]
  have aFlag : flagLoc ∈ writeLocations c := by simp [flagLoc, writeLocations]
  have aError : errorLoc ∈ writeLocations c := by simp [errorLoc, writeLocations]
  have rFlag : flagLoc ∈ readLocations c := by simp [flagLoc, readLocations]
  let q44 := stepped c q40 40 (fun q => patchWord q (p.physical stateLoc) 3)
  have p4044 : Fetched c.base q40 [(relativeAddress c.base 40, none, some (stateLoc, 8))] q44 := by
    apply writeAt e fq40 40 (by decide) pc40 (r 10) (r 5) 8 stateLoc c.timer.conn 3
      rfl aState (connAligned e 8 (by decide))
      (read10 _ _ (atStage q40c (by decide))) (read5 _ _ (atStage q40d (by decide)))
      (decode40 _ (e.platform.cpu q40 fq40).2)
    rw [observeAt c q40 40 (by decide) pc40, q40c]
    rfl
  have fq44 : FrontFrame p c q44 := afterWrite e fq40 40 _ _ aState
  have pc44 : q44.regs.get? .PC = some (relativeAddress c.base 44) := read_put _ _ _
  have q44c : q44.regs.get? .x10 = some c.timer.conn := connAfterStore c q40 40 _ _ q40c
  have flagsBefore : mappedBytes (view p q44) flagLoc 8 = flags p c := by
    change mappedBytes (view p (patchWord (stage c q40 40) (p.physical stateLoc) 3)) flagLoc 8 = _
    rw [readOther e _ flagLoc stateLoc 3 rFlag aState (by unfold flagLoc stateLoc flagsOffset stateOffset; bv_omega)]
    have before := Quic.CloseTimer.RISCV64.mappedMemEq p (stage c q40 40) (beforeCommit p c) flagLoc mem
    rw [before]
    have unchanged := readOther e c.timer.initial flagLoc errorLoc (errorWord p c) rFlag aError
      (by unfold flagLoc errorLoc flagsOffset errorOffset; bv_omega)
    unfold beforeCommit
    split
    · rw [readOther e _ flagLoc (c.timer.conn + reasonOffset) _ rFlag (by simp [writeLocations])
        (by unfold flagLoc flagsOffset reasonOffset; bv_omega)]
      exact unchanged
    · exact unchanged
  let q48 := stepped c q44 44 (fun q => put q .x5 (flags p c))
  have p4448 : Fetched c.base q44 [(relativeAddress c.base 44, some (flagLoc, 8), none)] q48 := by
    apply readAt e fq44 44 (by decide) pc44 (r 10) (r 5) 72 flagLoc c.timer.conn (flags p c)
      rfl rFlag (connAligned e 72 (by decide)) flagsBefore
      (read10 _ _ (atStage q44c (by decide))) rfl (decode44 _ (e.platform.cpu q44 fq44).2)
    rw [observeAt c q44 44 (by decide) pc44, q44c]
    rfl
  have fq48 : FrontFrame p c q48 := afterReg fq44 44 .x5 (flags p c) (by simp [clobbered])
  have pc48 : q48.regs.get? .PC = some (relativeAddress c.base 48) := read_put _ _ _
  have q48d : q48.regs.get? .x5 = some (flags p c) :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  have q48c : q48.regs.get? .x10 = some c.timer.conn := keep10 c q44 44 .x5 _ (by decide) q44c
  let finalFlags := flags p c ||| 516
  let q52 := stepped c q48 48 (fun q => put q .x5 finalFlags)
  have p4852 : Fetched c.base q48 [plain c.base 48] q52 :=
    regLogic e fq48 48 (by decide) pc48 .ORI (by simp) 516 (flags p c) q48d
      (decode48 _ (e.platform.cpu q48 fq48).2) (observeAt _ _ 48 (by decide) pc48)
  have fq52 : FrontFrame p c q52 := afterReg fq48 48 .x5 finalFlags (by simp [clobbered])
  have pc52 : q52.regs.get? .PC = some (relativeAddress c.base 52) := read_put _ _ _
  have q52d : q52.regs.get? .x5 = some finalFlags :=
    (read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ _ _)
  have q52c : q52.regs.get? .x10 = some c.timer.conn := keep10 c q48 48 .x5 _ (by decide) q48c
  let q56 := stepped c q52 52 (fun q => patchWord q (p.physical flagLoc) finalFlags)
  have p5256 : Fetched c.base q52 [(relativeAddress c.base 52, none, some (flagLoc, 8))] q56 := by
    apply writeAt e fq52 52 (by decide) pc52 (r 10) (r 5) 72 flagLoc c.timer.conn finalFlags
      rfl aFlag (connAligned e 72 (by decide))
      (read10 _ _ (atStage q52c (by decide))) (read5 _ _ (atStage q52d (by decide)))
      (decode52 _ (e.platform.cpu q52 fq52).2)
    rw [observeAt c q52 52 (by decide) pc52, q52c]
    rfl
  have fq56 : FrontFrame p c q56 := afterWrite e fq52 52 _ _ aFlag
  have pc56 : q56.regs.get? .PC = some (relativeAddress c.base 56) := read_put _ _ _
  have q56c : q56.regs.get? .x10 = some c.timer.conn := connAfterStore c q52 52 _ _ q52c
  have post := tailJump e fq56 pc56
  refine ⟨_, join p3640 (join p4044 (join p4448 (join p4852 (join p5256 post)))),
    branchedFrame fq56 _, read_put _ _ _, ?_, ?_⟩
  · exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans q56c)
  · have stateMem := Quic.CloseTimer.RISCV64.wordMem (stage c q40 40) (beforeCommit p c)
      (p.physical stateLoc) 3 mem
    have flagMem := Quic.CloseTimer.RISCV64.wordMem (stage c q52 52)
      (patchWord (beforeCommit p c) (p.physical stateLoc) 3) (p.physical flagLoc) finalFlags stateMem
    exact flagMem.trans (congrArg (·.mem) (commitStores p c))

theorem prefix_equal : PrefixExpected := by
  intro p c e
  obtain ⟨s, front, frame, mem, conn, n, pc⟩ := firstTests e
  by_cases old : 3 ≤ (lifecycle p c).toNat
  · rw [if_pos old] at pc
    obtain ⟨t, tail, ff, ret, status, same⟩ := noChange e frame pc
    refine ⟨t, ?_, ff, ?_⟩
    · simpa [frontTrace, old] using join front tail
    · simp [old, ret, status, same.trans mem]
  · rw [if_neg old] at pc
    obtain ⟨m, between, frameM, memM, connM, pcM⟩ := recordClose e frame mem conn pc
    obtain ⟨t, back, frameT, tail, finalConn, memT⟩ := commitClose e frameM memM connM pcM
    refine ⟨t, ?_, frameT, ?_⟩
    · simpa [frontTrace, old, tailTrace, recordTrace, reasonTrace, List.append_assoc] using join front (join between back)
    · simp [old, tail, finalConn, memT]

end Quic.ConnClose.RISCV64
