import Proofs.QuicVgetRISCV64Decode
import Proofs.RISCV64RegisterPresence
import Proofs.QuicVgetReference

noncomputable section
namespace Quic.Vget.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private abbrev reg : BitVec 5 → regidx := .Regidx
private abbrev addr (c : Context) (i : Nat) : Address := relativeAddress c.base i
private abbrev pcAt (c : Context) (s : RAMMachine) (i : Nat) := s.regs.get? .PC = some (addr c i)
private abbrev frame (c : Context) (s : RAMMachine) := ProtectedFrame c.footprint c.initial s
private def Ready (c : Context) (s : RAMMachine) (i : Nat) : Prop := frame c s ∧ pcAt c s i
private def after (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

private theorem alignedSite (c : Context) (e : Entry c) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (addr c i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, e.baseAligned,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]

private theorem fetch_at (c : Context) (e : Entry c) (s : RAMMachine) (f : frame c s)
    (i : Nat) (site : i ∈ sites) (pc : pcAt c s i) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base ((if i = 58 then c.upper else halfword (i + 2)) ++ halfword i)) s := by
  have even : ∀ i ∈ sites, i % 2 = 0 := by decide +kernel
  exact fetch_from_initial_frame e.platform f _ _ _ (e.codeScope i site).1
    (e.codeScope i site).2.1 (e.codeScope i site).2.2 (e.fetchAt i site) e.misa pc (alignedSite c e i (even i site))

private theorem fetchRetired (c : Context) (e : Entry c) (s t : RAMMachine)
    (i w : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (inst : instruction) (table : expandedAt i = some (w, inst))
    (ret : (retireDecoded executeSite w inst).run s = .ok true t) :
    (retireFetched executeSite).run s = .ok true t := by
  have dec := decode_image s i site (zca_of_frame ready.1 e.misa)
    (landing_disabled_of_frame ready.1 e.misa e.supervisor e.machine e.privilege)
  rw [table] at dec
  have fixed : expand inst = inst := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [expandedAt, Option.some.injEq, Prod.mk.injEq] at table
       rw [← table.2]
       rfl)
  have runDecoder (d : SailM instruction) (n : Nat)
      (go : ((d >>= fun x => pure (n, expand x)) : SailM (Nat × instruction)).run s = .ok (w, inst) s) :
      (d >>= retireDecoded executeSite n).run s = .ok true t := by
    rw [run_bind] at go ⊢
    cases h : d.run s with
    | error => simp [h] at go
    | ok next state =>
      simp only [h, run_pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at go
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := go
      simpa only [retireDecoded, executeSite, fixed] using ret
  simp only [retireFetched, run_bind, fetch_at c e s ready.1 i site ready.2]
  by_cases comp : isRVC (halfword i) = true
  · simp only [comp, if_true]
    apply runDecoder
    simpa only [decodeAt, comp, if_true] using dec
  · have last : i ≠ 58 := by
      intro eq
      subst i
      exact comp (by decide)
    simp only [comp, last, if_false]
    apply runDecoder
    simpa only [decodeAt, comp, if_false] using dec

private theorem addSite (c : Context) (i w : Nat) : addr c i + BitVec.ofNat 64 w = addr c (i + w) := by
  simp [relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetOf (c : Context) (i : Nat) (small : i < 2^64) :
    (addr c i - c.base).toNat = i := by
  change (c.base + BitVec.ofNat 64 i - c.base).toNat = i
  rw [BitVec.add_comm c.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem observePure (c : Context) (s : RAMMachine) (i : Nat)
    (pc : pcAt c s i) (small : i < 2^64)
    (h0 : i ≠ 0) (h4 : i ≠ 4) (h22 : i ≠ 22) (h36 : i ≠ 36) (h50 : i ≠ 50) :
    observeAt c.base s = some (addr c i, none, none) := by
  unfold observeAt
  rw [show s.regs.get? .PC = some (addr c i) from pc]
  change (match (addr c i - c.base).toNat with
    | 0 => _ | 4 => _ | 22 => _ | 36 => _ | 50 => _ | _ => _) = _
  rw [offsetOf c i small]
  split <;> simp_all

private theorem stepAt {c : Context} (e : Entry c) {s a t : RAMMachine}
    (i w : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (inst : instruction) (table : expandedAt i = some (w, inst))
    (event : TraceEvent) (ob : observeAt c.base s = some event)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) = .ok (.Retire_Success ()) a)
    (dest : Address) (destPC : a.regs.get? .nextPC = some dest)
    {trace : List TraceEvent} (suffix : Fetched c.base (put a .PC dest) trace t) :
    Fetched c.base s (event :: trace) t := by
  apply Fetched.next ob _ suffix
  apply fetchRetired c e s _ i w ready site inst table
  apply retire_decoded executeSite w inst _ dest ready.2 _ destPC
  rwa [addSite]

private theorem afterReady (c : Context) (s : RAMMachine) (i : Nat) (f : frame c s)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) :
    Ready c (after s (addr c i) r v) i :=
  ⟨frame_trans f (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister])
    r v scratch .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

private theorem writeAt {c : Context} (e : Entry c) {s t : RAMMachine} (i w : Nat)
    (ready : Ready c s i) (site : i ∈ sites) (inst : instruction) (table : expandedAt i = some (w, inst))
    (r : Register) (v : RegisterType r) (rne : r ≠ .nextPC)
    (event : TraceEvent) (ob : observeAt c.base s = some event)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) r v))
    {trace : List TraceEvent} (suffix : Fetched c.base (after s (addr c (i + w)) r v) trace t) :
    Fetched c.base s (event :: trace) t := by
  refine stepAt e i w ready site inst table event ob effect _ ?_ suffix
  rw [read_put_other _ _ _ _ (Ne.symm rne), read_put]

private def Prefix (c : Context) (s u : RAMMachine) (events : List TraceEvent) : Prop :=
  ∀ {t trace}, Fetched c.base u trace t → Fetched c.base s (events ++ trace) t

private theorem joinPrefix {c : Context} {s q u : RAMMachine} {xs ys : List TraceEvent}
    (x : Prefix c s q xs) (y : Prefix c q u ys) : Prefix c s u (xs ++ ys) := by
  intro t trace tail
  simpa only [List.append_assoc] using x (y tail)

private def event (c : Context) (i : Nat) : TraceEvent := (addr c i, none, none)

private theorem pureWrite {c : Context} (e : Entry c) {s : RAMMachine} (i w : Nat)
    (ready : Ready c s i) (site : i ∈ sites) (inst : instruction) (table : expandedAt i = some (w, inst))
    (r : Register) (v : RegisterType r) (rn : r ≠ .nextPC)
    (noData : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 22 ∧ i ≠ 36 ∧ i ≠ 50)
    (small : i < 2^64)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) r v)) :
    Prefix c s (after s (addr c (i + w)) r v) [event c i] := by
  intro t trace tail
  exact writeAt e i w ready site inst table r v rn _ (observePure c s i ready.2 small
    noData.1 noData.2.1 noData.2.2.1 noData.2.2.2.1 noData.2.2.2.2) effect tail

private def jumpState (s : RAMMachine) (fall dest : Address) : RAMMachine :=
  put (put (put s .nextPC fall) .nextPC dest) .PC dest

private theorem jumpReady (c : Context) (s : RAMMachine) (i : Nat) (f : frame c s) :
    Ready c (jumpState s fall (addr c i)) i :=
  ⟨frame_trans f (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister])
    .nextPC _ (by simp [ScratchRegister]) .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

private theorem noDataJump {c : Context} (e : Entry c) {s : RAMMachine} (i w : Nat)
    (ready : Ready c s i) (site : i ∈ sites)
    (inst : instruction) (table : expandedAt i = some (w, inst))
    (noData : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 22 ∧ i ≠ 36 ∧ i ≠ 50)
    (small : i < 2^64) (dest : Address)
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) .nextPC dest)) :
    Prefix c s (put (put (put s .nextPC (addr c (i + w))) .nextPC dest) .PC dest) [event c i] := by
  intro t trace tail
  exact stepAt e i w ready site inst table _ (observePure c s i ready.2 small
    noData.1 noData.2.1 noData.2.2.1 noData.2.2.2.1 noData.2.2.2.2) effect dest (read_put _ _ _) tail

private theorem loadWord (c : Context) (e : Entry c) (s : RAMMachine) (f : frame c s)
    (source : (rX_bits (reg 11)).run s = .ok c.capacity s) :
    (executeSite (.LOAD (0, reg 11, reg 15, false, 8))).run s =
      .ok (.Retire_Success ()) (put s .x15 (available c)) := by
  have ram := e.platform.transport _ _ _ _ _ f.1 f.2 e.capacityScope e.readCapacity
  have unm := e.platform.transformLoad _ _ _ f.1 e.unmaskedCapacity
  have mode := e.platform.userMode _ _ _ f.1 e.modeGrant
  have stat := (f.1 .mstatus (by simp [ScratchRegister])).symm.trans e.statusReg
  have user := (f.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have read := registerWordRead (reg 11) source (off := 0) (by simpa using unm) c.status c.mode
    stat e.mp user mode (by simpa using ram) (by simpa using e.capacityAligned)
  have grant : (vmem_read (reg 11) (sign_extend (m := 64) (0 : BitVec 12)) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (available c)) s := by simpa [available] using read
  have width : ((PreSail.assert (Int.toNat (8 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [executeSite, executeExpanded, expand, execute_LOAD, run_bind]
  erw [width]
  simp only [show Int.toNat (8 : Int) = 8 from rfl]
  erw [grant]
  change (wX_bits _ (extend_value false (available c)) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  erw [show extend_value false (available c) = available c from BitVec.signExtend_eq _]
  rfl

private theorem initialCount (c : Context) (e : Entry c) :
    let s := after c.initial (addr c 2) .x15 (available c)
    Ready c s 2 ∧ Prefix c c.initial s [(addr c 0, some (c.capacity, 8), none)] := by
  let p := put c.initial .nextPC (addr c 2)
  have f : frame c p := frame_put _ _ .nextPC _ (by simp [ScratchRegister])
  have cap : p.regs.get? .x11 = some c.capacity := (read_put_other _ _ _ _ (by decide)).trans e.capacityReg
  have rr : (rX_bits (reg 11)).run p = .ok c.capacity p := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x11 _ cap]
  refine ⟨afterReady c c.initial 2 (frame_refl _ _) .x15 _ (by simp [ScratchRegister]), ?_⟩
  intro t trace tail
  have pc : pcAt c c.initial 0 := by change c.initial.regs.get? .PC = some (c.base + 0); simpa using e.pc
  have ob : observeAt c.base c.initial = some (addr c 0, some (c.capacity, 8), none) := by
    unfold observeAt
    rw [show c.initial.regs.get? .PC = some (addr c 0) from pc]
    simp only [bind, Option.bind, offsetOf c 0 (by decide), e.capacityReg]
    rfl
  exact writeAt e 0 2 ⟨frame_refl _ _, pc⟩ (by decide) _ rfl .x15 _ (by decide) _
    ob (loadWord c e p f rr) tail

private def jumpEffect (s : RAMMachine) (fall dest : Address) (taken : Bool) :=
  if taken then put (put s .nextPC fall) .nextPC dest else put s .nextPC fall

private def branchState (s : RAMMachine) (fall dest : Address) (taken : Bool) :=
  put (jumpEffect s fall dest taken) .PC (if taken then dest else fall)

private def branchTaken (op : bop) (a b : Address) : Bool :=
  match op with
  | .BEQ => a == b
  | .BLTU => decide (a.toNat < b.toNat)
  | .BGEU => decide (b.toNat ≤ a.toNat)
  | _ => false

private theorem branchAt {c : Context} (e : Entry c) {s : RAMMachine}
    (i w j : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (imm : BitVec 13) (op : bop) (lhs rhs : regidx)
    (table : expandedAt i = some (w, .BTYPE (imm, rhs, lhs, op)))
    (supported : op = .BEQ ∨ op = .BLTU ∨ op = .BGEU)
    (target : addr c i + sign_extend (m := 64) imm = addr c j) (even : j % 2 = 0)
    (noData : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 22 ∧ i ≠ 36 ∧ i ≠ 50) (small : i < 2^64)
    (a b : Address)
    (readA : (rX_bits lhs).run (put s .nextPC (addr c (i + w))) = .ok a (put s .nextPC (addr c (i + w))))
    (readB : (rX_bits rhs).run (put s .nextPC (addr c (i + w))) = .ok b (put s .nextPC (addr c (i + w)))) :
    let taken := branchTaken op a b
    let u := branchState s (addr c (i + w)) (addr c j) taken
    Ready c u (if taken then j else i + w) ∧ Prefix c s u [event c i] := by
  let p := put s .nextPC (addr c (i + w))
  have f : frame c p := frame_trans ready.1 (frame_put c.footprint s .nextPC _ (by simp [ScratchRegister]))
  have pc : p.regs.get? .PC = some (addr c i) := (read_put_other _ _ _ _ (by decide)).trans ready.2
  have jump : (jump_to (addr c j)).run p = .ok (.Retire_Success ()) (put p .nextPC (addr c j)) :=
    permit_jump p _ (alignedSite c e j even) (zca_of_frame f e.misa)
  have actual : (executeSite (.BTYPE (imm, rhs, lhs, op))).run p =
      .ok (.Retire_Success ()) (jumpEffect s (addr c (i + w)) (addr c j) (branchTaken op a b)) := by
    change (rX_bits lhs).run p = .ok a p at readA
    change (rX_bits rhs).run p = .ok b p at readB
    have cmp : zopz0zI_u a b = decide (a.toNat < b.toNat) := by simp [zopz0zI_u, Sail.BitVec.toNatInt]
    rcases supported with rfl|rfl|rfl
    · by_cases h : a = b
      · simpa [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, h, run_read _ .PC _ pc, target] using jump
      · simp [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, h, RETIRE_SUCCESS, p]
    · by_cases h : a.toNat < b.toNat
      · simpa [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, cmp, h, run_read _ .PC _ pc, target] using jump
      · simp [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, cmp, h, RETIRE_SUCCESS, p]
    · by_cases h : b.toNat ≤ a.toNat
      · simpa [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, zopz0zKzJ_u, Sail.BitVec.toNatInt, h, run_read _ .PC _ pc, target, Functions.not] using jump
      · simp [executeSite, executeExpanded, expand, execute_BTYPE, run_bind, readA, readB, run_pure,
          branchTaken, jumpEffect, zopz0zKzJ_u, Sail.BitVec.toNatInt, h, RETIRE_SUCCESS, p, Functions.not]
  let take := branchTaken op a b
  have finish (taken : Bool) (ret : (executeSite (.BTYPE (imm, rhs, lhs, op))).run p =
      .ok (.Retire_Success ()) (jumpEffect s (addr c (i + w)) (addr c j) taken)) :
      Ready c (branchState s (addr c (i + w)) (addr c j) taken) (if taken then j else i + w) ∧
      Prefix c s (branchState s (addr c (i + w)) (addr c j) taken) [event c i] := by
    cases taken
    · refine ⟨⟨frame_trans f (frame_put _ _ .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩, ?_⟩
      intro t trace tail
      exact stepAt e i w ready site _ table _ (observePure c s i ready.2 small noData.1 noData.2.1
        noData.2.2.1 noData.2.2.2.1 noData.2.2.2.2) ret _ (read_put _ _ _) tail
    · exact ⟨jumpReady c s j ready.1, noDataJump e i w ready site _ table noData small _ ret⟩
  exact finish take actual

private theorem linkReturn {c : Context} (e : Entry c) {s : RAMMachine} (i : Nat) (ready : Ready c s i)
    (site : i ∈ sites) (table : expandedAt i = some (2, .JALR (0, reg 1, reg 0)))
    (noData : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 22 ∧ i ≠ 36 ∧ i ≠ 50) (small : i < 2^64)
    (link : s.regs.get? .x1 = some c.target) :
    Prefix c s (jumpState s (addr c (i + 2)) c.target) [event c i] := by
  let p := put s .nextPC (addr c (i + 2))
  have f : frame c p := frame_trans ready.1 (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
  have r : p.regs.get? .x1 = some c.target := (read_put_other _ _ _ _ (by decide)).trans link
  have go := run_link_return p c.target (addr c (i + 2)) r (read_put _ _ _) e.targetAligned
    (zca_of_frame f e.misa) (landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege)
  intro t trace tail
  exact noDataJump e i 2 ready site _ table noData small c.target go tail

private theorem const10 (s : RAMMachine) (imm : BitVec 12) :
    (executeSite (.ITYPE (imm, reg 0, reg 10, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x10 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (reg 0)).run s = .ok 0 s := rfl
  simp only [executeSite, executeExpanded, expand, execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private def Kept (s t : RAMMachine) : Prop :=
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
    r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → t.regs.get? r = s.regs.get? r) ∧ RetainsRegs s t

private def Complete (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.target ∧
  t.regs.get? .x10 = some (statusWord (available c) (readByte c) c.input) ∧ Kept c.initial t

private theorem keptTrans {s t u : RAMMachine} (a : Kept s t) (b : Kept t u) : Kept s u := by
  refine ⟨?_,fun r hr => b.2 r (a.2 r hr)⟩
  intro r hp hn h10 h13 h14 h15 h16 h17
  exact (b.1 r hp hn h10 h13 h14 h15 h16 h17).trans (a.1 r hp hn h10 h13 h14 h15 h16 h17)

private theorem keptPut (s : RAMMachine) (r : Register) (v : RegisterType r)
    (scratch : r = .PC ∨ r = .nextPC ∨ r = .x10 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17) :
    Kept s (put s r v) := by
  refine ⟨?_,(RetainsRegs.refl s).set r v⟩
  intro q hp hn h10 h13 h14 h15 h16 h17
  apply read_put_other
  rcases scratch with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem keptAfter (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (scratch : r = .PC ∨ r = .nextPC ∨ r = .x10 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17) :
    Kept s (after s pc r v) :=
  keptTrans (keptPut s .nextPC pc (by simp)) (keptTrans (keptPut _ r v scratch) (keptPut _ .PC pc (by simp)))

private theorem keptBranch (s : RAMMachine) (fall target : Address) (take : Bool) :
    Kept s (branchState s fall target take) := by
  cases take
  · exact keptTrans (keptPut s .nextPC fall (by simp)) (keptPut _ .PC fall (by simp))
  · exact keptTrans (keptPut s .nextPC fall (by simp))
      (keptTrans (keptPut _ .nextPC target (by simp)) (keptPut _ .PC target (by simp)))

private theorem branchRegs (s : RAMMachine) (fall target : Address) (take : Bool)
    (r : Register) (hp : r ≠ .PC) (hn : r ≠ .nextPC) :
    (branchState s fall target take).regs.get? r = s.regs.get? r := by
  cases take <;> simp [branchState, jumpEffect, read_put_other, hp, hn]

private theorem branchMem (s : RAMMachine) (fall target : Address) (take : Bool) :
    (branchState s fall target take).mem = s.mem := by
  cases take <;> rfl

private theorem afterRead (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (hp : r ≠ .PC) : (after s pc r v).regs.get? r = some v := by
  rw [after, read_put_other _ _ _ _ hp, read_put]

private theorem afterOther (s : RAMMachine) (pc : Address) (r q : Register) (v : RegisterType r)
    (hp : q ≠ .PC) (hn : q ≠ .nextPC) (hq : q ≠ r) :
    (after s pc r v).regs.get? q = s.regs.get? q := by
  simp [after, read_put_other, hp, hn, hq]

private theorem jumpRegs (s : RAMMachine) (fall target : Address) (r : Register)
    (hp : r ≠ .PC) (hn : r ≠ .nextPC) :
    (jumpState s fall target).regs.get? r = s.regs.get? r := branchRegs s fall target true r hp hn

private theorem firstBranch (c : Context) (e : Entry c) :
    let s := after c.initial (addr c 2) .x15 (available c)
    let b := available c == 0#64
    let u := branchState s (addr c 4) (addr c 56) b
    Ready c u (if b then 56 else 4) ∧
      Prefix c c.initial u [(addr c 0, some (c.capacity, 8), none), event c 2] := by
  dsimp only
  let s := after c.initial (addr c 2) .x15 (available c)
  let p := put s .nextPC (addr c 4)
  have count : p.regs.get? .x15 = some (available c) :=
    (read_put_other _ _ _ _ (by decide)).trans (afterRead _ _ _ _ (by decide))
  have rx : (rX_bits (reg 15)).run p = .ok (available c) p := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x15 _ count]
  have dest : addr c 2 + sign_extend (m := 64) (54 : BitVec 13) = addr c 56 := addSite c 2 54
  obtain ⟨ready, pre⟩ := initialCount c e
  have h := branchAt e 2 2 56 ready (by decide) 54 .BEQ (reg 15) (reg 0) rfl (by simp)
    dest (by decide) (by decide) (by decide) (available c) 0#64 rx rfl
  exact ⟨h.1, joinPrefix pre h.2⟩

private theorem executeError (c : Context) (e : Entry c) (s : RAMMachine) (ready : Ready c s 56)
    (link : s.regs.get? .x1 = some c.target) :
    ∃ t, Fetched c.base s [event c 56, event c 58] t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some c.target ∧ t.regs.get? .x10 = some 2#64 ∧ Kept s t := by
  let h := after s (addr c 58) .x10 2#64
  let t := jumpState h (addr c 60) c.target
  have f : Ready c h 58 := afterReady c s 58 ready.1 .x10 _ (by simp [ScratchRegister])
  have l : h.regs.get? .x1 = some c.target :=
    (afterOther s _ .x10 .x1 _ (by decide) (by decide) (by decide)).trans link
  have p : Prefix c s h [event c 56] :=
    pureWrite e 56 2 ready (by decide) _ rfl .x10 2#64 (by decide) (by decide) (by decide) (const10 _ 2)
  have q : Prefix c h t [event c 58] :=
    linkReturn e 58 f (by decide) rfl (by decide) (by decide) l
  refine ⟨t, joinPrefix p q (.done _), rfl, read_put _ _ _, ?_, ?_⟩
  · exact (jumpRegs h _ _ .x10 (by decide) (by decide)).trans (afterRead _ _ _ _ (by decide))
  · exact keptTrans (keptAfter s _ .x10 _ (by simp)) (keptBranch h _ _ true)

private theorem executeEmpty (c : Context) (e : Entry c) (empty : available c = 0#64) :
    ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      Complete c t ∧ (expectedTrace c).length ≤ expectedSteps := by
  let a := after c.initial (addr c 2) .x15 (available c)
  let s := branchState a (addr c 4) (addr c 56) true
  have ha := firstBranch c e
  have taken : (available c == 0#64) = true := by simp [empty]
  dsimp only at ha
  rw [taken] at ha
  have next : Ready c s 56 := ha.1
  have prior : Prefix c c.initial s [(addr c 0, some (c.capacity, 8), none), event c 2] := ha.2
  have l : s.regs.get? .x1 = some c.target := by
    change (branchState a _ _ true).regs.get? .x1 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    change (after c.initial _ .x15 _).regs.get? .x1 = _
    rw [
      afterOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.link
  obtain ⟨t, fetch, sameMem, pc, status, regs⟩ := executeError c e s next l
  have decoded := reference_cases (available c) (readByte c) c.input c.initial.mem
    (fun w v => (patchWord (patchWord c.initial c.physical w) (relativeAddress c.physical 8) v).mem)
  change _ ∧ referenceMemory c = _ at decoded
  simp only [empty, ne_eq, not_true_eq_false, false_and, if_false] at decoded
  have shape : expectedTrace c = [(addr c 0, some (c.capacity, 8), none), event c 2, event c 56, event c 58] := by
    simp [expectedTrace, path, empty, event]
  refine ⟨t, ?_, sameMem.trans decoded.2.symm, ⟨pc, ?_, ?_⟩, by simp [shape, expectedSteps]⟩
  · rw [shape]
    exact prior fetch
  · rw [empty, decoded.1]
    exact status
  · exact keptTrans (keptTrans (keptAfter c.initial _ .x15 _ (by simp)) (keptBranch a _ _ true)) regs

private theorem loadByte (c : Context) (e : Entry c) (s : RAMMachine) (f : frame c s)
    (src dst : BitVec 5) (r : Register) (embed : BitVec 64 → RegisterType r)
    (write : ∀ (v : BitVec 64), (wX_bits (reg dst) v).run s = .ok () (put s r (embed v)))
    (i : Nat) (bound : i < min (available c).toNat 8)
    (source : (rX_bits (reg src)).run s = .ok (relativeAddress c.input i) s) :
    (executeSite (.LOAD (0, reg src, reg dst, true, 1))).run s =
      .ok (.Retire_Success ()) (put s r (embed ((readByte c (relativeAddress c.input i)).zeroExtend 64))) := by
  let a := relativeAddress c.input i
  have ram := e.platform.transport _ _ _ _ _ f.1 f.2 (e.inputScope i bound) (e.readInput i bound)
  have unm := e.platform.transformLoad _ _ _ f.1 (e.unmaskedInput i bound)
  have mode := e.platform.userMode _ _ _ f.1 e.modeGrant
  have stat := (f.1 .mstatus (by simp [ScratchRegister])).symm.trans e.statusReg
  have user := (f.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have read := registerWidth1Read (reg src) source (off := 0) (by simpa using unm) c.status c.mode
    stat e.mp user mode (by simpa using ram) (Nat.mod_one _)
  have grant : (vmem_read (reg src) (sign_extend (m := 64) (0 : BitVec 12)) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (readByte c a)) s := by simpa [readByte, a] using read
  have width : ((PreSail.assert (Int.toNat (1 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [executeSite, executeExpanded, expand, execute_LOAD, run_bind]
  erw [width]
  simp only [show Int.toNat (1 : Int) = 1 from rfl]
  erw [grant]
  change ((wX_bits _ (extend_value true (readByte c a))) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [run_bind, write]
  rfl

private theorem loadAt {c : Context} (e : Entry c) {s : RAMMachine}
    (i off : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (src dst : BitVec 5) (r : Register) (embed : BitVec 64 → RegisterType r)
    (table : expandedAt i = some (4, .LOAD (0, reg src, reg dst, true, 1)))
    (write : ∀ (m : RAMMachine) (v : BitVec 64), (wX_bits (reg dst) v).run m = .ok () (put m r (embed v)))
    (bound : off < min (available c).toNat 8) (rn : r ≠ .nextPC)
    (source : (rX_bits (reg src)).run (put s .nextPC (addr c (i + 4))) =
      .ok (relativeAddress c.input off) (put s .nextPC (addr c (i + 4))))
    (ob : observeAt c.base s = some (addr c i, some (relativeAddress c.input off, 1), none)) :
    Prefix c s (after s (addr c (i + 4)) r (embed ((readByte c (relativeAddress c.input off)).zeroExtend 64)))
      [(addr c i, some (relativeAddress c.input off, 1), none)] := by
  intro t trace tail
  let p := put s .nextPC (addr c (i + 4))
  have f : frame c p := frame_trans ready.1 (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
  exact writeAt e i 4 ready site _ table r _ rn _ ob (loadByte c e p f src dst r embed (write p) off bound source) tail

private theorem smallPure (i : Nat) :
    i ∈ [2, 8, 12, 14, 18, 24, 28, 32, 40, 42, 46, 48, 52, 54, 56, 58] →
    (i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 22 ∧ i ≠ 36 ∧ i ≠ 50) ∧ i < 2^64 := by decide +kernel +revert

private theorem aluWrite {c : Context} (e : Entry c) {s : RAMMachine} (i w : Nat)
    (ready : Ready c s i) (site : i ∈ sites) (inst : instruction) (table : expandedAt i = some (w, inst))
    (r : Register) (v : RegisterType r)
    (scratch : ScratchRegister r) (rn : r ≠ .nextPC)
    (pureSite : i ∈ [2, 8, 12, 14, 18, 24, 28, 32, 40, 42, 46, 48, 52, 54, 56, 58])
    (effect : (executeSite inst).run (put s .nextPC (addr c (i + w))) =
      .ok (.Retire_Success ()) (put (put s .nextPC (addr c (i + w))) r v)) :
    Ready c (after s (addr c (i + w)) r v) (i + w) ∧
      Prefix c s (after s (addr c (i + w)) r v) [event c i] :=
  ⟨afterReady c s _ ready.1 r v scratch,
    pureWrite e i w ready site inst table r v rn (smallPure i pureSite).1 (smallPure i pureSite).2 effect⟩

private theorem right6 (s : RAMMachine) (word : Address) (r : s.regs.get? .x13 = some word) :
    (executeSite (.SHIFTIOP (6, reg 13, reg 14, .SRLI))).run s =
      .ok (.Retire_Success ()) (put s .x14 (word >>> (6 : Nat))) := by
  have h : (rX_bits (reg 13)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ r]
  simp only [executeSite, executeExpanded, expand, execute_SHIFTIOP, run_bind, h, run_pure]
  rfl

private theorem one16 (s : RAMMachine) :
    (executeSite (.ITYPE (1, reg 0, reg 16, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x16 1#64) := rfl

private theorem width14 (s : RAMMachine) (tag : Address)
    (r : s.regs.get? .x14 = some tag) (one : s.regs.get? .x16 = some 1#64) :
    (executeSite (.RTYPE (reg 14, reg 16, reg 14, .SLL))).run s =
      .ok (.Retire_Success ()) (put s .x14 (1#64 <<< (tag.toNat % 64))) := by
  have h : (rX_bits (reg 14)).run s = .ok tag s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ r]
  have u : (rX_bits (reg 16)).run s = .ok 1#64 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 _ one]
  simp only [executeSite, executeExpanded, expand, execute_RTYPE, run_bind, h, u, run_pure]
  rfl

private theorem widthWord (b : BitVec 8) :
    (1#64 <<< ((((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat) % 64)) = BitVec.ofNat 64 (tagWidth b) := by
  have h := b.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : b.toNat / 2^6 < 64)]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem mask15 (s : RAMMachine) (first : BitVec 8) (r : s.regs.get? .x13 = some (first.zeroExtend 64)) :
    (executeSite (.ITYPE (63, reg 13, reg 15, .ANDI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (firstPayload first)) := by
  have h : (rX_bits (reg 13)).run s = .ok (first.zeroExtend 64) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ r]
  have eq : (first.zeroExtend 64 &&& 63#64) = firstPayload first := by
    apply BitVec.eq_of_toNat_eq
    simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  simp only [executeSite, executeExpanded, expand, execute_ITYPE, run_bind, h, run_pure]
  erw [eq]
  rfl

private theorem widthEq (c : Context) (h : available c ≠ 0#64) :
    selectedWidth c = tagWidth (readByte c c.input) := by
  simp [selectedWidth, width, h, tagWidth]

private def prefixTrace (c : Context) : List TraceEvent :=
  [(addr c 0, some (c.capacity, 8), none), event c 2,
   (addr c 4, some (c.input, 1), none), event c 8, event c 12, event c 14, event c 18]

private def branchAfter (c : Context) (s : RAMMachine) :=
  branchState s (addr c 22) (addr c 56) (decide ((available c).toNat < selectedWidth c))

private structure Classified (c : Context) (s : RAMMachine) : Prop where
  ready : Ready c s (if (available c).toNat < selectedWidth c then 56 else 22)
  memory : s.mem = c.initial.mem
  kept : Kept c.initial s
  input : s.regs.get? .x10 = some c.input
  first : s.regs.get? .x13 = some ((readByte c c.input).zeroExtend 64)
  width : s.regs.get? .x14 = some (BitVec.ofNat 64 (selectedWidth c))
  cursor : s.regs.get? .x16 = some 1#64

private theorem classify (c : Context) (e : Entry c) (nonzero : available c ≠ 0#64) :
    ∃ s, Classified c s ∧ Prefix c c.initial s (prefixTrace c) := by
  let p := after c.initial (addr c 2) .x15 (available c)
  let q := branchState p (addr c 4) (addr c 56) false
  let v := readByte c c.input
  let b := after q (addr c 8) .x13 (v.zeroExtend 64)
  let d := after b (addr c 12) .x14 ((v.zeroExtend 64 : Word) >>> (6 : Nat))
  let f := after d (addr c 14) .x16 1#64
  let g := after f (addr c 18) .x14 (BitVec.ofNat 64 (selectedWidth c))
  let t := branchAfter c g
  have init := firstBranch c e
  have no : (available c == 0#64) = false := by simp [nonzero]
  dsimp only at init
  rw [no] at init
  have qr : Ready c q 4 := init.1
  have qin : q.regs.get? .x10 = some c.input := by
    change (branchState p _ _ false).regs.get? .x10 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact (afterOther c.initial _ .x15 .x10 _ (by decide) (by decide) (by decide)).trans e.inputReg
  let m := put q .nextPC (addr c 8)
  have xin : m.regs.get? .x10 = some (relativeAddress c.input 0) := by
    change m.regs.get? .x10 = some (c.input + 0#64)
    rw [read_put_other _ _ _ _ (by decide), qin, BitVec.add_zero]
  have readIn : (rX_bits (reg 10)).run m = .ok (relativeAddress c.input 0) m := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ xin]
  have obs : observeAt c.base q = some (addr c 4, some (relativeAddress c.input 0, 1), none) := by
    unfold observeAt
    rw [show q.regs.get? .PC = some (addr c 4) from qr.2]
    simp only [bind, Option.bind, offsetOf c 4 (by decide), qin]
    change some (addr c 4, some (c.input, 1), none) = some (addr c 4, some (c.input + 0#64, 1), none)
    rw [BitVec.add_zero]
  have limit : 0 < min (available c).toNat 8 := by
    have positive : (available c).toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
    omega
  have load : Prefix c q b [(addr c 4, some (c.input, 1), none)] := by
    intro z trace tail
    have t' : Fetched c.base (after q (addr c 8) .x13 ((readByte c (relativeAddress c.input 0)).zeroExtend 64)) trace z := by
      simpa only [show relativeAddress c.input 0 = c.input by simp [relativeAddress]] using tail
    simpa only [show relativeAddress c.input 0 = c.input by simp [relativeAddress]] using
      (loadAt e 4 0 qr (by decide) 10 13 .x13 id rfl (fun _ _ => rfl) limit (by decide) readIn obs t')
  have br : Ready c b 8 := afterReady c q 8 qr.1 .x13 _ (by simp [ScratchRegister])
  have b13 : b.regs.get? .x13 = some (v.zeroExtend 64) := afterRead _ _ _ _ (by decide)
  have dr : Ready c d 12 ∧ Prefix c b d [event c 8] := aluWrite e 8 4 br (by decide) _ rfl .x14 _
    (by simp [ScratchRegister]) (by decide) (by decide)
    (right6 _ _ ((read_put_other _ _ _ _ (by decide)).trans b13))
  have fr : Ready c f 14 ∧ Prefix c d f [event c 12] := aluWrite e 12 2 dr.1 (by decide) _ rfl .x16 _
    (by simp [ScratchRegister]) (by decide) (by decide) (one16 _)
  let k := put f .nextPC (addr c 18)
  have tag : k.regs.get? .x14 = some ((v.zeroExtend 64 : Word) >>> (6 : Nat)) :=
    (read_put_other _ _ _ _ (by decide)).trans ((afterOther _ _ .x16 .x14 _ (by decide) (by decide) (by decide)).trans
      (afterRead _ _ _ _ (by decide)))
  have one : k.regs.get? .x16 = some 1#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (afterRead _ _ _ _ (by decide))
  have gr : Ready c g 18 ∧ Prefix c f g [event c 14] := by
    have h := width14 k _ tag one
    rw [widthWord, ← widthEq c nonzero] at h
    exact aluWrite e 14 4 fr.1 (by decide) _ rfl .x14 _ (by simp [ScratchRegister]) (by decide) (by decide) h
  let j := put g .nextPC (addr c 22)
  have j15 : j.regs.get? .x15 = some (available c) := by
    change (put (after (after (after (after (branchState p _ _ false) _ .x13 _) _ .x14 _) _ .x16 _) _ .x14 _) .nextPC _).regs.get? .x15 = _
    rw [read_put_other _ _ _ _ (by decide), afterOther _ _ _ _ _ (by decide) (by decide) (by decide),
      afterOther _ _ _ _ _ (by decide) (by decide) (by decide),
      afterOther _ _ _ _ _ (by decide) (by decide) (by decide),
      afterOther _ _ _ _ _ (by decide) (by decide) (by decide), branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact afterRead _ _ _ _ (by decide)
  have j14 : j.regs.get? .x14 = some (BitVec.ofNat 64 (selectedWidth c)) :=
    (read_put_other _ _ _ _ (by decide)).trans (afterRead _ _ _ _ (by decide))
  have r15 : (rX_bits (reg 15)).run j = .ok (available c) j := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read j .x15 _ j15]
  have r14 : (rX_bits (reg 14)).run j = .ok (BitVec.ofNat 64 (selectedWidth c)) j := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read j .x14 _ j14]
  have dest : addr c 18 + sign_extend (m := 64) (38 : BitVec 13) = addr c 56 := addSite c 18 38
  have wBound := (width_bounds v).2
  rw [← widthEq c nonzero] at wBound
  have eq : (BitVec.ofNat 64 (selectedWidth c)).toNat = selectedWidth c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fin := branchAt e 18 4 56 gr.1 (by decide) 38 .BLTU (reg 15) (reg 14) rfl (by simp)
    dest (by decide) (by decide) (by decide) _ _ r15 r14
  dsimp only [branchTaken] at fin
  rw [eq] at fin
  have tready : Ready c t (if (available c).toNat < selectedWidth c then 56 else 22) := by
    simpa only [t, branchAfter, decide_eq_true_eq] using fin.1
  have kp : Kept c.initial p := keptAfter _ _ .x15 _ (by simp)
  have kq : Kept c.initial q := keptTrans kp (keptBranch _ _ _ _)
  have kb : Kept c.initial b := keptTrans kq (keptAfter _ _ .x13 _ (by simp))
  have kd : Kept c.initial d := keptTrans kb (keptAfter _ _ .x14 _ (by simp))
  have kf : Kept c.initial f := keptTrans kd (keptAfter _ _ .x16 _ (by simp))
  have kg : Kept c.initial g := keptTrans kf (keptAfter _ _ .x14 _ (by simp))
  have kt : Kept c.initial t := keptTrans kg (keptBranch _ _ _ _)
  refine ⟨t, ⟨tready, branchMem _ _ _ _, kt, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (branchState g _ _ _).regs.get? .x10 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact (afterOther _ _ .x14 .x10 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x16 .x10 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x14 .x10 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x13 .x10 _ (by decide) (by decide) (by decide)).trans qin)))
  · change (branchState g _ _ _).regs.get? .x13 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact (afterOther _ _ .x14 .x13 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x16 .x13 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x14 .x13 _ (by decide) (by decide) (by decide)).trans b13))
  · change (branchState g _ _ _).regs.get? .x14 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact afterRead _ _ _ _ (by decide)
  · change (branchState g _ _ _).regs.get? .x16 = _
    rw [branchRegs _ _ _ _ _ (by decide) (by decide)]
    exact (afterOther _ _ .x14 .x16 _ (by decide) (by decide) (by decide)).trans
      (afterRead _ _ _ _ (by decide))
  · exact joinPrefix init.2 (joinPrefix load (joinPrefix dr.2 (joinPrefix fr.2 (joinPrefix gr.2 fin.2))))

private theorem executeShort (c : Context) (e : Entry c) (nz : available c ≠ 0#64)
    (short : (available c).toNat < selectedWidth c) :
    ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      Complete c t ∧ (expectedTrace c).length ≤ expectedSteps := by
  obtain ⟨s, data, pre⟩ := classify c e nz
  have ready : Ready c s 56 := by simpa only [if_pos short] using data.ready
  have link := (data.kept.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.link
  obtain ⟨t, tail, mem, pc, status, regs⟩ := executeError c e s ready link
  have shape : expectedTrace c = prefixTrace c ++ [event c 56, event c 58] := by
    simp [expectedTrace, path, nz, Nat.not_le_of_lt short, prefixTrace, event]
  have decoded := reference_cases (available c) (readByte c) c.input c.initial.mem
    (fun w v => (patchWord (patchWord c.initial c.physical w) (relativeAddress c.physical 8) v).mem)
  change _ ∧ referenceMemory c = _ at decoded
  simp only [← show selectedWidth c = width (available c) (readByte c) c.input from rfl,
    Nat.not_le_of_lt short, and_false, if_false] at decoded
  refine ⟨t, ?_, mem.trans (data.memory.trans decoded.2.symm), ⟨pc, ?_, keptTrans data.kept regs⟩, ?_⟩
  · rw [shape]
    exact pre tail
  · rwa [decoded.1]
  · simp [shape, prefixTrace, expectedSteps]

private theorem patchRegs (s : RAMMachine) (p v : Address) : (patchWord s p v).regs = s.regs := by
  simp only [patchWord, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  rfl

private theorem patchMem (s t : RAMMachine) (p v : Address) (h : s.mem = t.mem) :
    (patchWord s p v).mem = (patchWord t p v).mem := by
  unfold patchWord
  induction List.range 8 generalizing s t with
  | nil => exact h
  | cons i is ih =>
    apply ih
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [h]

private def stored (s : RAMMachine) (pc physical word : Address) : RAMMachine :=
  put (patchWord (put s .nextPC pc) physical word) .PC pc

private theorem storedKept (s : RAMMachine) (pc physical word : Address) : Kept s (stored s pc physical word) := by
  refine ⟨?_,(((RetainsRegs.refl s).set .nextPC pc).wordStore physical word).set .PC pc⟩
  intro r hp hn _ _ _ _ _ _
  simp [stored, patchRegs, read_put_other, hp, hn]

private theorem storedOther (s : RAMMachine) (pc physical word : Address) (r : Register)
    (hp : r ≠ .PC) (hn : r ≠ .nextPC) :
    (stored s pc physical word).regs.get? r = s.regs.get? r := by
  simp [stored, patchRegs, read_put_other, hp, hn]

private theorem storeEffect (s : RAMMachine) (address physical word : Address)
    (src : BitVec 5) (imm : BitVec 12)
    (source : (rX_bits (reg src)).run s = .ok word s)
    (out : (rX_bits (reg 12)).run s = .ok address s)
    (permission : OrdinaryWordWrite s (address + sign_extend (m := 64) imm) physical)
    (aligned : (address + sign_extend (m := 64) imm).toNat % 8 = 0) :
    (executeSite (.STORE (imm, reg src, reg 12, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical word) := by
  have unm := permission.unmasked
  have writes := virtualWordWrite permission aligned word
  have access : (vmem_write (reg 12) (sign_extend (m := 64) imm) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at out
    simp only [EStateM.run] at out unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, out, unm, writes,
      SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (Int.toNat (8 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [executeSite, executeExpanded, expand, execute_STORE, run_bind, run_pure]
  erw [width]
  simp only [show Int.toNat (8 : Int) = 8 from rfl]
  erw [source]
  dsimp only
  erw [low, access]
  rfl

private theorem storeAt {c : Context} (e : Entry c) {s : RAMMachine}
    (i : Nat) (ready : Ready c s i) (site : i ∈ sites)
    (src : BitVec 5) (imm : BitVec 12) (word physical : Address)
    (table : expandedAt i = some (2, .STORE (imm, reg src, reg 12, 8)))
    (permission : OrdinaryWordWrite c.initial (c.output + sign_extend (m := 64) imm) physical)
    (aligned : (c.output + sign_extend (m := 64) imm).toNat % 8 = 0)
    (apart : ∀ i, i < 8 → ¬ c.footprint (physical + BitVec.ofNat 64 i).toNat)
    (outputReg : s.regs.get? .x12 = some c.output)
    (source : (rX_bits (reg src)).run (put s .nextPC (addr c (i + 2))) =
      .ok word (put s .nextPC (addr c (i + 2))))
    (ob : observeAt c.base s = some (addr c i, none, some (c.output + sign_extend (m := 64) imm, 8))) :
    Ready c (stored s (addr c (i + 2)) physical word) (i + 2) ∧
    Prefix c s (stored s (addr c (i + 2)) physical word)
      [(addr c i, none, some (c.output + sign_extend (m := 64) imm, 8))] := by
  let m := put s .nextPC (addr c (i + 2))
  let a := patchWord m physical word
  have frameM : frame c m := frame_trans ready.1 (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
  have frameA : frame c a := frame_trans frameM (frame_patchWord _ _ _ _ apart)
  have readable : (rX_bits (reg 12)).run m = .ok c.output m := by
    have h := (read_put_other s .nextPC .x12 (addr c (i + 2)) (by decide)).trans outputReg
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ h]
  have perm := e.wordRAM.transport _ _ _ _ frameM permission
  refine ⟨⟨frame_trans frameA (frame_put _ _ .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩, ?_⟩
  intro t trace tail
  refine stepAt e i 2 ready site _ table _ ob (storeEffect m _ _ _ src imm source readable perm aligned) _ ?_ tail
  change (patchWord m physical word).regs.get? .nextPC = _
  rw [patchRegs, read_put]

private structure LoopEntry (c : Context) (s : RAMMachine) (w n : Nat) : Prop where
  ready : Ready c s 28
  kept : Kept c.initial s
  input : s.regs.get? .x10 = some c.input
  width : s.regs.get? .x14 = some (BitVec.ofNat 64 w)
  cursor : s.regs.get? .x16 = some (BitVec.ofNat 64 n)
  acc : s.regs.get? .x15 = some (accumulator (readByte c) c.input (n - 1))
  mem : s.mem = (patchWord c.initial c.physical (BitVec.ofNat 64 w)).mem

private def setupTrace (c : Context) : List TraceEvent :=
  [(addr c 22, none, some (c.output, 8)), event c 24]

private theorem setup (c : Context) (e : Entry c) (s : RAMMachine) (data : Classified c s)
    (fit : selectedWidth c ≤ (available c).toNat) :
    ∃ u, LoopEntry c u (selectedWidth c) 1 ∧ Prefix c s u (setupTrace c) := by
  let w := BitVec.ofNat 64 (selectedWidth c)
  let a := stored s (addr c 24) c.physical w
  let u := after a (addr c 28) .x15 (firstPayload (readByte c c.input))
  have ready : Ready c s 22 := by simpa only [if_neg (Nat.not_lt_of_ge fit)] using data.ready
  have out := (data.kept.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.outputReg
  let p := put s .nextPC (addr c 24)
  have src : (rX_bits (reg 14)).run p = .ok w p := by
    have h := (read_put_other s .nextPC .x14 (addr c 24) (by decide)).trans data.width
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x14 _ h]
    rfl
  have ob : observeAt c.base s = some (addr c 22, none, some (c.output + sign_extend (m := 64) (0 : BitVec 12), 8)) := by
    unfold observeAt
    rw [show s.regs.get? .PC = some (addr c 22) from ready.2]
    simp only [bind, Option.bind, offsetOf c 22 (by decide), out]
    change some (addr c 22, none, some (c.output, 8)) = some (addr c 22, none, some (c.output + 0#64, 8))
    rw [BitVec.add_zero]
  have add0 : c.output + sign_extend (m := 64) (0 : BitVec 12) = c.output := BitVec.add_zero _
  obtain ⟨r, pre⟩ := storeAt e 22 ready (by decide) 14 0 w c.physical rfl
    (by rw [add0]; exact e.writeWidth) (by rw [add0]; exact e.outputAligned) (fun i hi => e.outputUnprotected i (by omega)) out src ob
  have a13 : a.regs.get? .x13 = some ((readByte c c.input).zeroExtend 64) :=
    (storedOther _ _ _ _ .x13 (by decide) (by decide)).trans data.first
  have mask := aluWrite e 24 4 r (by decide) _ rfl .x15 _ (by simp [ScratchRegister]) (by decide) (by decide)
    (mask15 _ _ ((read_put_other _ _ _ _ (by decide)).trans a13))
  refine ⟨u, ⟨mask.1, ?_, ?_, ?_, ?_, afterRead _ _ _ _ (by decide), ?_⟩, ?_⟩
  · exact keptTrans (keptTrans data.kept (storedKept _ _ _ _)) (keptAfter _ _ .x15 _ (by simp))
  · exact (afterOther _ _ .x15 .x10 _ (by decide) (by decide) (by decide)).trans
      ((storedOther _ _ _ _ .x10 (by decide) (by decide)).trans data.input)
  · exact (afterOther _ _ .x15 .x14 _ (by decide) (by decide) (by decide)).trans
      ((storedOther _ _ _ _ .x14 (by decide) (by decide)).trans data.width)
  · exact (afterOther _ _ .x15 .x16 _ (by decide) (by decide) (by decide)).trans
      ((storedOther _ _ _ _ .x16 (by decide) (by decide)).trans data.cursor)
  · change (patchWord (put s .nextPC (addr c 24)) c.physical w).mem = _
    exact patchMem _ _ _ _ data.memory
  · intro z trace tail
    have chain := joinPrefix pre mask.2 tail
    simpa only [setupTrace, add0] using chain

private theorem loopBranch (c : Context) (e : Entry c) (s : RAMMachine) (w n : Nat)
    (wn : w ≤ 8) (nn : n ≤ 8) (inv : LoopEntry c s w n) :
    let u := branchState s (addr c 32) (addr c 50) (decide (w ≤ n))
    Ready c u (if w ≤ n then 50 else 32) ∧ Prefix c s u [event c 28] := by
  let p := put s .nextPC (addr c 32)
  have width : p.regs.get? .x14 = some (BitVec.ofNat 64 w) :=
    (read_put_other _ _ _ _ (by decide)).trans inv.width
  have cur : p.regs.get? .x16 = some (BitVec.ofNat 64 n) :=
    (read_put_other _ _ _ _ (by decide)).trans inv.cursor
  have r14 : (rX_bits (reg 14)).run p = .ok (BitVec.ofNat 64 w) p := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x14 _ width]
  have r16 : (rX_bits (reg 16)).run p = .ok (BitVec.ofNat 64 n) p := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x16 _ cur]
  have target : addr c 28 + sign_extend (m := 64) (22 : BitVec 13) = addr c 50 := addSite c 28 22
  have h := branchAt e 28 4 50 inv.ready (by decide) 22 .BGEU (reg 16) (reg 14) rfl (by simp)
    target (by decide) (by decide) (by decide) _ _ r16 r14
  dsimp only [branchTaken] at h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64),
    decide_eq_true_eq] at h
  exact h

private theorem addAddress (s : RAMMachine) (base idx : Address)
    (r10 : s.regs.get? .x10 = some base) (r16 : s.regs.get? .x16 = some idx) :
    (executeSite (.RTYPE (reg 16, reg 10, reg 17, .ADD))).run s =
      .ok (.Retire_Success ()) (put s .x17 (base + idx)) := by
  have a : (rX_bits (reg 10)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ r10]
  have b : (rX_bits (reg 16)).run s = .ok idx s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 _ r16]
  simp only [executeSite, executeExpanded, expand, execute_RTYPE, run_bind, a, b, run_pure]
  rfl

private theorem shiftAcc (s : RAMMachine) (word : Address) (r : s.regs.get? .x15 = some word) :
    (executeSite (.SHIFTIOP (8, reg 15, reg 15, .SLLI))).run s =
      .ok (.Retire_Success ()) (put s .x15 (word <<< (8 : Nat))) := by
  have a : (rX_bits (reg 15)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ r]
  simp only [executeSite, executeExpanded, expand, execute_SHIFTIOP, run_bind, a, run_pure]
  rfl

private theorem orAcc (s : RAMMachine) (acc byte : Address)
    (r15 : s.regs.get? .x15 = some acc) (r17 : s.regs.get? .x17 = some byte) :
    (executeSite (.RTYPE (reg 17, reg 15, reg 15, .OR))).run s =
      .ok (.Retire_Success ()) (put s .x15 (acc ||| byte)) := by
  have a : (rX_bits (reg 15)).run s = .ok acc s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ r15]
  have b : (rX_bits (reg 17)).run s = .ok byte s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 _ r17]
  simp only [executeSite, executeExpanded, expand, execute_RTYPE, run_bind, a, b, run_pure]
  rfl

private theorem incCursor (s : RAMMachine) (word : Address) (r : s.regs.get? .x16 = some word) :
    (executeSite (.ITYPE (1, reg 16, reg 16, .ADDI))).run s =
      .ok (.Retire_Success ()) (put s .x16 (word + 1#64)) := by
  have a : (rX_bits (reg 16)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 _ r]
  simp only [executeSite, executeExpanded, expand, execute_ITYPE, run_bind, a, run_pure]
  rfl

private theorem jumpBack (c : Context) (e : Entry c) (s : RAMMachine) (ready : Ready c s 48) :
    let u := jumpState s (addr c 50) (addr c 28)
    Ready c u 28 ∧ Prefix c s u [event c 48] := by
  let p := put s .nextPC (addr c 50)
  have fp : frame c p := frame_trans ready.1 (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
  have pc : p.regs.get? .PC = some (addr c 48) := (read_put_other _ _ _ _ (by decide)).trans ready.2
  have ret : (get_next_pc ()).run p = .ok (addr c 50) p := run_read _ .nextPC _ (read_put _ _ _)
  have dest : addr c 48 + sign_extend (m := 64) (-20 : BitVec 21) = addr c 28 := by
    change (c.base + 48#64) + (-20#64) = c.base + 28#64
    rw [BitVec.add_assoc]
    rfl
  have j := permit_jump p (addr c 28) (alignedSite c e 28 (by decide)) (zca_of_frame fp e.misa)
  have effect : (executeSite (.JAL ((-20 : BitVec 21), reg 0))).run p =
      .ok (.Retire_Success ()) (put p .nextPC (addr c 28)) := by
    simp only [executeSite, executeExpanded, expand, execute_JAL, run_bind, run_pure, ret,
      run_read _ .PC _ pc, dest, j]
    rfl
  refine ⟨jumpReady c s 28 ready.1, ?_⟩
  intro t trace tail
  exact noDataJump e 48 2 ready (by decide) _ rfl (by decide) (by decide) _ effect tail

private def iterationTrace (c : Context) (n : Nat) : List TraceEvent :=
  [event c 28, event c 32, (addr c 36, some (relativeAddress c.input n, 1), none),
   event c 40, event c 42, event c 46, event c 48]

private theorem iteration (c : Context) (e : Entry c) (s : RAMMachine) (w n : Nat)
    (wmax : w ≤ 8) (fits : w ≤ (available c).toNat) (positive : 1 ≤ n) (bound : n < w)
    (inv : LoopEntry c s w n) :
    ∃ u, LoopEntry c u w (n + 1) ∧ Prefix c s u (iterationTrace c n) := by
  let b := branchState s (addr c 32) (addr c 50) false
  let address := relativeAddress c.input n
  let byte := readByte c address
  let oldAcc := accumulator (readByte c) c.input (n - 1)
  let a := after b (addr c 36) .x17 address
  let d := after a (addr c 40) .x17 (byte.zeroExtend 64)
  let f := after d (addr c 42) .x15 (oldAcc <<< (8 : Nat))
  let g := after f (addr c 46) .x15 (appendByte oldAcc byte)
  let h := after g (addr c 48) .x16 (BitVec.ofNat 64 (n + 1))
  let u := jumpState h (addr c 50) (addr c 28)
  have branch := loopBranch c e s w n wmax (by omega) inv
  dsimp only at branch
  have no : decide (w ≤ n) = false := by simp [Nat.not_le_of_lt bound]
  simp only [if_neg (Nat.not_le_of_lt bound), no] at branch
  have br : Ready c b 32 := branch.1
  have b10 : b.regs.get? .x10 = some c.input :=
    (branchRegs _ _ _ _ .x10 (by decide) (by decide)).trans inv.input
  have b16 : b.regs.get? .x16 = some (BitVec.ofNat 64 n) :=
    (branchRegs _ _ _ _ .x16 (by decide) (by decide)).trans inv.cursor
  have ad := addAddress (put b .nextPC (addr c 36)) c.input (BitVec.ofNat 64 n)
    ((read_put_other _ _ _ _ (by decide)).trans b10) ((read_put_other _ _ _ _ (by decide)).trans b16)
  have ar : Ready c a 36 ∧ Prefix c b a [event c 32] := aluWrite e 32 4 br (by decide) _ rfl .x17 _
    (by simp [ScratchRegister]) (by decide) (by decide) ad
  have a17 : a.regs.get? .x17 = some address := afterRead _ _ _ _ (by decide)
  let p := put a .nextPC (addr c 40)
  have read17 : (rX_bits (reg 17)).run p = .ok address p := by
    have aa := (read_put_other a .nextPC .x17 (addr c 40) (by decide)).trans a17
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x17 _ aa]
  have ob : observeAt c.base a = some (addr c 36, some (address, 1), none) := by
    unfold observeAt
    rw [show a.regs.get? .PC = some (addr c 36) from ar.1.2]
    simp only [bind, Option.bind, offsetOf c 36 (by decide), a17]
    rfl
  have load : Prefix c a d [(addr c 36, some (address, 1), none)] := by
    intro t trace tail
    exact loadAt e 36 n ar.1 (by decide) 17 17 .x17 id rfl (fun _ _ => rfl) (by omega) (by decide)
      read17 ob tail
  have dr : Ready c d 40 := afterReady c a 40 ar.1.1 .x17 _ (by simp [ScratchRegister])
  have da : d.regs.get? .x15 = some oldAcc :=
    (afterOther _ _ .x17 .x15 _ (by decide) (by decide) (by decide)).trans
      ((afterOther _ _ .x17 .x15 _ (by decide) (by decide) (by decide)).trans
       ((branchRegs _ _ _ _ .x15 (by decide) (by decide)).trans inv.acc))
  have fr : Ready c f 42 ∧ Prefix c d f [event c 40] := aluWrite e 40 2 dr (by decide) _ rfl .x15 _
    (by simp [ScratchRegister]) (by decide) (by decide)
    (shiftAcc _ _ ((read_put_other _ _ _ _ (by decide)).trans da))
  have f17 : f.regs.get? .x17 = some (byte.zeroExtend 64) :=
    (afterOther _ _ .x15 .x17 _ (by decide) (by decide) (by decide)).trans (afterRead _ _ _ _ (by decide))
  have f15 : f.regs.get? .x15 = some (oldAcc <<< (8 : Nat)) := afterRead _ _ _ _ (by decide)
  have gr : Ready c g 46 ∧ Prefix c f g [event c 42] := aluWrite e 42 4 fr.1 (by decide) _ rfl .x15 _
    (by simp [ScratchRegister]) (by decide) (by decide) (orAcc _ _ _
      ((read_put_other _ _ _ _ (by decide)).trans f15)
      ((read_put_other _ _ _ _ (by decide)).trans f17))
  have g16 : g.regs.get? .x16 = some (BitVec.ofNat 64 n) := by
    change (after (after (after (after b _ .x17 _) _ .x17 _) _ .x15 _) _ .x15 _).regs.get? .x16 = _
    rw [afterOther _ _ .x15 .x16 _ (by decide) (by decide) (by decide),
      afterOther _ _ .x15 .x16 _ (by decide) (by decide) (by decide),
      afterOther _ _ .x17 .x16 _ (by decide) (by decide) (by decide),
      afterOther _ _ .x17 .x16 _ (by decide) (by decide) (by decide)]
    exact b16
  have hr : Ready c h 48 ∧ Prefix c g h [event c 46] := by
    have inc := incCursor _ _ ((read_put_other g .nextPC .x16 (addr c 48) (by decide)).trans g16)
    have natAdd : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add n 1).symm
    rw [natAdd] at inc
    exact aluWrite e 46 2 gr.1 (by decide) _ rfl .x16 _ (by simp [ScratchRegister]) (by decide) (by decide) inc
  have back := jumpBack c e h hr.1
  have kb : Kept c.initial b := keptTrans inv.kept (keptBranch _ _ _ _)
  have ka : Kept c.initial a := keptTrans kb (keptAfter _ _ .x17 _ (by simp))
  have kd : Kept c.initial d := keptTrans ka (keptAfter _ _ .x17 _ (by simp))
  have kf : Kept c.initial f := keptTrans kd (keptAfter _ _ .x15 _ (by simp))
  have kg : Kept c.initial g := keptTrans kf (keptAfter _ _ .x15 _ (by simp))
  have kh : Kept c.initial h := keptTrans kg (keptAfter _ _ .x16 _ (by simp))
  have ku : Kept c.initial u := keptTrans kh (keptBranch _ _ _ true)
  refine ⟨u, ⟨back.1, ku, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (jumpState h _ _).regs.get? .x10 = _
    rw [jumpRegs _ _ _ _ (by decide) (by decide)]
    change (after (after (after (after (after b _ .x17 _) _ .x17 _) _ .x15 _) _ .x15 _) _ .x16 _).regs.get? .x10 = _
    repeat rw [afterOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact b10
  · change (jumpState h _ _).regs.get? .x14 = _
    rw [jumpRegs _ _ _ _ (by decide) (by decide)]
    change (after (after (after (after (after b _ .x17 _) _ .x17 _) _ .x15 _) _ .x15 _) _ .x16 _).regs.get? .x14 = _
    repeat rw [afterOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (branchRegs _ _ _ _ .x14 (by decide) (by decide)).trans inv.width
  · change (jumpState h _ _).regs.get? .x16 = _
    rw [jumpRegs _ _ _ _ (by decide) (by decide)]
    exact afterRead _ _ _ _ (by decide)
  · change (jumpState h _ _).regs.get? .x15 = _
    rw [jumpRegs _ _ _ _ (by decide) (by decide)]
    change (after g _ .x16 _).regs.get? .x15 = _
    rw [afterOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    have finalAcc : appendByte oldAcc byte = accumulator (readByte c) c.input (n + 1 - 1) := by
      rw [show n+1-1 = (n-1)+1 by omega, accumulator_succ, show n-1+1 = n by omega]
    rw [← finalAcc]
    exact afterRead _ _ _ _ (by decide)
  · exact (branchMem s (addr c 32) (addr c 50) false).trans inv.mem
  · intro t trace tail
    exact branch.2 (ar.2 (load (fr.2 (gr.2 (hr.2 (back.2 tail))))))

private def finishTrace (c : Context) : List TraceEvent :=
  [event c 28, (addr c 50, none, some (relativeAddress c.output 8, 8)), event c 52, event c 54]

private theorem finish (c : Context) (e : Entry c) (s : RAMMachine) (w : Nat)
    (wmax : w ≤ 8) (inv : LoopEntry c s w w) :
    ∃ t, Fetched c.base s (finishTrace c) t ∧
      t.mem = (patchWord (patchWord c.initial c.physical (BitVec.ofNat 64 w)) (relativeAddress c.physical 8)
        (accumulator (readByte c) c.input (w - 1))).mem ∧
      t.regs.get? .PC = some c.target ∧ t.regs.get? .x10 = some 0#64 ∧ Kept c.initial t := by
  let b := branchState s (addr c 32) (addr c 50) true
  let value := accumulator (readByte c) c.input (w - 1)
  let a := stored b (addr c 52) (relativeAddress c.physical 8) value
  let q := after a (addr c 54) .x10 0#64
  let t := jumpState q (addr c 56) c.target
  have branch := loopBranch c e s w w wmax wmax inv
  dsimp only at branch
  simp only [Nat.le_refl, if_true, decide_true] at branch
  have br : Ready c b 50 := branch.1
  have bk : Kept c.initial b := keptTrans inv.kept (keptBranch _ _ _ true)
  have bm : b.mem = (patchWord c.initial c.physical (BitVec.ofNat 64 w)).mem :=
    (branchMem _ _ _ true).trans inv.mem
  have b15 : b.regs.get? .x15 = some value :=
    (branchRegs _ _ _ _ .x15 (by decide) (by decide)).trans inv.acc
  have b12 := (bk.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.outputReg
  let p := put b .nextPC (addr c 52)
  have src : (rX_bits (reg 15)).run p = .ok value p := by
    have hh := (read_put_other b .nextPC .x15 (addr c 52) (by decide)).trans b15
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read p .x15 _ hh]
  have ob : observeAt c.base b = some (addr c 50, none, some (relativeAddress c.output 8, 8)) := by
    unfold observeAt
    rw [show b.regs.get? .PC = some (addr c 50) from br.2]
    simp only [bind, Option.bind, offsetOf c 50 (by decide), b12]
    rfl
  have aligned : (relativeAddress c.output 8).toNat % 8 = 0 := by
    change (c.output + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, e.outputAligned]
    rfl
  have sep : ∀ i, i < 8 → ¬ c.footprint (relativeAddress c.physical 8 + BitVec.ofNat 64 i).toNat := by
    intro i hi
    have h := e.outputUnprotected (8 + i) (by omega)
    simpa only [relativeAddress, BitVec.ofNat_add, BitVec.add_assoc] using h
  have sr := storeAt e 50 br (by decide) 15 8 value (relativeAddress c.physical 8) rfl
    e.writeValue aligned sep b12 src ob
  have qr : Ready c q 54 ∧ Prefix c a q [event c 52] := aluWrite e 52 2 sr.1 (by decide) _ rfl .x10 0#64
    (by simp [ScratchRegister]) (by decide) (by decide) (const10 _ 0)
  have qk : Kept c.initial q := keptTrans (keptTrans bk (storedKept _ _ _ _)) (keptAfter _ _ .x10 _ (by simp))
  have link := (qk.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e.link
  have ret : Prefix c q t [event c 54] := linkReturn e 54 qr.1 (by decide) rfl (by decide) (by decide) link
  refine ⟨t, ?_, ?_, read_put _ _ _, ?_, keptTrans qk (keptBranch _ _ _ true)⟩
  · exact branch.2 (sr.2 (qr.2 (ret (.done _))))
  · change (patchWord p (relativeAddress c.physical 8) value).mem = _
    exact patchMem _ _ _ _ bm
  · exact (jumpRegs q _ _ .x10 (by decide) (by decide)).trans (afterRead _ _ _ _ (by decide))

private def loopTrace (c : Context) (i : Nat) : Nat → List TraceEvent
  | 0 => finishTrace c
  | n+1 => iterationTrace c i ++ loopTrace c (i+1) n

private theorem runLoop (c : Context) (e : Entry c) (w : Nat)
    (wmax : w ≤ 8) (fits : w ≤ (available c).toNat)
    (n remaining : Nat) (complete : n + remaining = w) (positive : 1 ≤ n)
    (s : RAMMachine) (inv : LoopEntry c s w n) :
    ∃ t, Fetched c.base s (loopTrace c n remaining) t ∧
      t.mem = (patchWord (patchWord c.initial c.physical (BitVec.ofNat 64 w)) (relativeAddress c.physical 8)
        (accumulator (readByte c) c.input (w - 1))).mem ∧
      t.regs.get? .PC = some c.target ∧ t.regs.get? .x10 = some 0#64 ∧ Kept c.initial t := by
  induction remaining generalizing n s with
  | zero =>
    have nw : n = w := by omega
    exact finish c e s w wmax (nw ▸ inv)
  | succ i ih =>
    obtain ⟨u, ent, pre⟩ := iteration c e s w n wmax fits positive (by omega) inv
    obtain ⟨t, tail, rest⟩ := ih (n + 1) (by omega) (by omega) u ent
    exact ⟨t, pre tail, rest⟩

private theorem loopTrace_eq (c : Context) (start count : Nat) :
    loopTrace c start count = ((List.range count).flatMap fun i => iterationTrace c (i + start)) ++ finishTrace c := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [loopTrace, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Function.comp_def, Nat.zero_add, List.append_assoc]
    have eq (i : Nat) : i.succ + start = i + (start + 1) := by omega
    simp [eq]

private theorem executeSuccess (c : Context) (e : Entry c) (nz : available c ≠ 0#64)
    (fits : selectedWidth c ≤ (available c).toNat) :
    ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      Complete c t ∧ (expectedTrace c).length ≤ expectedSteps := by
  let w := selectedWidth c
  have ranges : 1 ≤ w ∧ w ≤ 8 := by
    simpa only [w, widthEq c nz] using width_bounds (readByte c c.input)
  obtain ⟨s, data, pre⟩ := classify c e nz
  obtain ⟨u, inv, mid⟩ := setup c e s data fits
  obtain ⟨t, tail, mem, pc, status, kept⟩ := runLoop c e w ranges.2 fits 1 (w - 1) (by omega) (by decide) u inv
  have decoded := reference_cases (available c) (readByte c) c.input c.initial.mem
    (fun w v => (patchWord (patchWord c.initial c.physical w) (relativeAddress c.physical 8) v).mem)
  change _ ∧ referenceMemory c = _ at decoded
  have fitPos : available c ≠ 0 ∧ width (available c) (readByte c) c.input ≤ (available c).toNat := ⟨nz, fits⟩
  simp only [if_pos fitPos] at decoded
  have shape : expectedTrace c = prefixTrace c ++ setupTrace c ++ loopTrace c 1 (w - 1) := by
    simp [expectedTrace, path, nz, fits, prefixTrace, setupTrace, loopTrace_eq, iterationTrace, finishTrace,
      event, w, List.append_assoc]
  refine ⟨t, ?_, mem.trans decoded.2.symm, ⟨pc, ?_, kept⟩, ?_⟩
  · rw [shape, List.append_assoc]
    exact pre (mid tail)
  · rwa [decoded.1]
  · rw [shape]
    have len (start count : Nat) : (loopTrace c start count).length = 7 * count + 4 := by
      induction count generalizing start with
      | zero => rfl
      | succ count ih => simp [loopTrace, iterationTrace, ih]; omega
    simp [prefixTrace, setupTrace, len, expectedSteps]
    omega

private theorem complete (c : Context) (e : Entry c) :
    ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      Complete c t ∧ (expectedTrace c).length ≤ expectedSteps := by
  by_cases hz : available c = 0#64
  · exact executeEmpty c e hz
  by_cases fits : selectedWidth c ≤ (available c).toNat
  · exact executeSuccess c e hz fits
  · exact executeShort c e hz (Nat.lt_of_not_ge fits)

theorem runWithRegisters (c : Context) (e : Entry c) :
    ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ expectedSteps ∧ RetainsRegs c.initial t := by
  obtain ⟨t,steps,mem,⟨pc,code,regs,present⟩,limit⟩ := complete c e
  exact ⟨t,steps,mem,⟨pc,code,regs⟩,limit,present⟩

private theorem contract : Contract := by
  intro c e
  obtain ⟨t,steps,mem,ret,limit,_⟩ := runWithRegisters c e
  exact ⟨t,steps,mem,ret,limit⟩

theorem public_trace : PublicTrace := by
  intro a b _ _ base wire count out _ length selector
  unfold expectedTrace
  rw [base, wire, count, out, length, selector]

theorem equal : EqualExpected :=
  ⟨contract, contract, contract, contract, contract, contract, contract, contract, contract, contract,
   contract, contract, contract, contract, contract, contract, contract, contract, contract,
   public_trace, public_trace, public_trace, public_trace, contract, public_trace,
   contract, contract, contract, contract⟩

#print axioms equal
#print axioms executeEmpty
#print axioms executeShort
#print axioms storeAt
#print axioms public_trace
end Quic.Vget.RISCV64
