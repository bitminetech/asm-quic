import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Memory

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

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

private theorem lowMul (v : Baseline.Address) :
    mult_to_bits_half .Signed .Signed v (352 : Baseline.Address) .Low = v * 352 := by
  change ((BitVec.ofInt 129 (v.toInt * (352 : Baseline.Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem mul_stride_effect {s after : RAMMachine} (lhs rhs dst : regidx) (index : Baseline.Address)
    (cursor : (rX_bits lhs).run s = .ok index s)
    (stride : (rX_bits rhs).run s = .ok 352 s)
    (written : (wX_bits dst (index * 352)).run s = .ok () after) :
    (execute_MUL rhs lhs dst { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, cursor, stride, run_pure]
  erw [lowMul, written]
  rfl

def linkWord : Option Flag → Word
  | none => noID
  | some row => BitVec.ofNat 64 row.1

def selectedAddress (b : Layout) : Option Nat → Word
  | none => 0
  | some slot => b.stream slot

def ScanImage (s : Guest) (m : RAMMachine) : List Flag → Prop
  | [] => True
  | row :: rest =>
    (liveWord s m (s.layout.idWord row.1) = noID ↔ row.2 = true) ∧
      liveWord s m (address (s.layout.stream row.1) nextOffset) = linkWord rest.head? ∧
      ScanImage s m rest

theorem scanImage_mem {s : Guest} {m t : RAMMachine} (same : t.mem = m.mem)
    {links : List Flag} (h : ScanImage s m links) : ScanImage s t links := by
  induction links with
  | nil => trivial
  | cons row rest ih =>
    obtain ⟨id, next, tail⟩ := h
    exact ⟨by rw [liveWord_mem same]; exact id, (liveWord_mem same _).trans next, ih tail⟩

def rowTrace (base : Baseline.Address) (b : Layout) (row : Flag) : List Access :=
  [plain base 38 4, plain base 42 4, plain base 46 2, readAt base 48 4 (b.idWord row.1),
    plain base 52 4] ++ (if row.2 then [plain base 56 2] else []) ++
    [readAt base 58 4 (address (b.stream row.1) nextOffset), plain base 62 2]

def scanTrace (base : Baseline.Address) (b : Layout) (links : List Flag) : List Access :=
  links.flatMap (rowTrace base b) ++ [plain base 38 4]

theorem slotAddress (b : Layout) (slot : Nat) :
    address b.state b.streamOffset + BitVec.ofNat 64 slot * 352 = b.stream slot := by
  unfold Layout.stream address streamSize
  change b.state + BitVec.ofNat 64 b.streamOffset + BitVec.ofNat 64 slot * BitVec.ofNat 64 352 = _
  rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem linkNotNone {p : Input} {b : Layout} (wf : WellFormed b p) {slot : Nat}
    (inTable : slot < b.streamCount) :
    BitVec.ofNat 64 slot ≠ noID := by
  have := wf.streamsBounded
  intro eq
  have hn := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slot < 2^64 by omega)] at hn
  change slot = 18446744073709551615 at hn
  omega

theorem testLink {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m)
    (pc : m.regs.get? .PC = some (address l.actualEntry 38))
    (v : Word) (cursor : m.regs.get? .x16 = some v) (sentinel : m.regs.get? .x7 = some noID) :
    Executes [plain l.actualEntry 38 4] m (jump l.actualEntry m (if v = noID then 64 else 42)) := by
  have h := branchStep e fr 38 64 4 (by decide) (by decide) (by decide) pc 26
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (r 16) (r 7) v noID rfl
    (read16 (read_staged cursor (by decide))) (read7 (read_staged sentinel (by decide)))
  simpa [branchCond] using h

theorem strideAddress {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) (slot : Nat)
    (pc : m.regs.get? .PC = some (address l.actualEntry 42))
    (cur : m.regs.get? .x16 = some (BitVec.ofNat 64 slot))
    (stride : m.regs.get? .x17 = some 352)
    (table : m.regs.get? .x12 = some (address s.layout.state s.layout.streamOffset)) :
    let a := update l.actualEntry m 42 4 .x5 (BitVec.ofNat 64 slot * 352)
    let t := update l.actualEntry a 46 2 .x5 (s.layout.stream slot)
    Executes [plain l.actualEntry 42 4, plain l.actualEntry 46 2] m t := by
  intro a t
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x5 _ (by simp [ScratchRegister])
  have wa : Executes [plain l.actualEntry 42 4] m a := by
    apply step_value e fr 42 4 (by decide) (by decide) pc _ rfl .x5 _ (by decide)
    · exact observedPlain pc (fun _ => rfl)
    · apply mul_stride_effect (r 16) (r 17) (r 5) _
        (read16 (read_staged cur (by decide))) (read17 (read_staged stride (by decide)))
      rfl
  have pa : a.regs.get? .PC = some (address l.actualEntry 46) := by id_regs
  have wt : Executes [plain l.actualEntry 46 2] a t := by
    apply step_value e fa 46 2 (by decide) (by decide) pa _ rfl .x5 _ (by decide)
    · exact observedPlain pa (fun _ => rfl)
    · let q := staged l.actualEntry a 46 2
      have lread : (rX_bits (r 5)).run q = .ok (BitVec.ofNat 64 slot * 352) q :=
        read5 (read_staged (show a.regs.get? .x5 = _ by id_regs) (by decide))
      have rread : (rX_bits (r 12)).run q = .ok (address s.layout.state s.layout.streamOffset) q :=
        read12 (read_staged (show a.regs.get? .x12 = _ by id_regs) (by decide))
      change (execute_RTYPE (r 12) (r 5) (r 5) .ADD).run q = _
      simp only [execute_RTYPE, run_bind, lread, rread, run_pure, RETIRE_SUCCESS]
      have ea := slotAddress s.layout slot
      rw [BitVec.add_comm (BitVec.ofNat 64 slot * 352)]
      rw [ea]
      rfl
  exact append wa wt

def selectAt (base : Baseline.Address) (m : RAMMachine) (v : Word) (pending : Bool) :
    RAMMachine :=
  if pending then update base (jump base m 56) 56 2 .x10 v else jump base m 58

theorem selectStep {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) (row : Flag)
    (pc : m.regs.get? .PC = some (address l.actualEntry 48))
    (ptr : m.regs.get? .x5 = some (s.layout.stream row.1))
    (sentinel : m.regs.get? .x7 = some noID)
    (domain : s.layout.idWord row.1 ∈ readAddresses (key l s))
    (pending : liveWord s m (s.layout.idWord row.1) = noID ↔ row.2 = true) :
    let v := liveWord s m (s.layout.idWord row.1)
    let a := update l.actualEntry m 48 4 .x6 v
    Executes ([readAt l.actualEntry 48 4 (s.layout.idWord row.1), plain l.actualEntry 52 4] ++
        (if row.2 then [plain l.actualEntry 56 2] else []))
      m (selectAt l.actualEntry a (s.layout.stream row.1) row.2) := by
  intro v a
  have first : Executes [readAt l.actualEntry 48 4 (s.layout.idWord row.1)] m a := by
    apply loadStep e fr 48 4 (by decide) (by decide) pc (r 5) (r 6) 32
      .x6 (by decide) _ _ rfl domain rfl (read5 ptr) (read5 (read_staged ptr (by decide))) v
    rfl
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x6 _ (by simp [ScratchRegister])
  have ap : a.regs.get? .PC = some (address l.actualEntry 52) := by id_regs
  have readV : a.regs.get? .x6 = some v := by id_regs
  have readS : a.regs.get? .x7 = some noID := by id_regs
  have next := branchStep e fa 52 58 4 (by decide) (by decide) (by decide) ap 6
    (branchTarget _ _ _ _ (by decide)) .BNE (by simp) (r 6) (r 7) v noID rfl
    (read6 (read_staged readV (by decide))) (read7 (read_staged readS (by decide)))
  cases h : row.2
  · have ne : v ≠ noID := by intro eq; simpa [h] using pending.mp eq
    simpa [selectAt, h, branchCond, ne] using append first next
  · have eq : v = noID := pending.mpr h
    have next' : Executes [plain l.actualEntry 52 4] a (jump l.actualEntry a 56) := by
      simpa [branchCond, eq] using next
    let q := jump l.actualEntry a 56
    have fq : ResidentFrame s.footprint s.machine q := jumpFrame fa 56
    have qp : q.regs.get? .PC = some (address l.actualEntry 56) := by id_regs
    have readP : q.regs.get? .x5 = some (s.layout.stream row.1) := by id_regs
    have last : Executes [plain l.actualEntry 56 2] q
        (update l.actualEntry q 56 2 .x10 (s.layout.stream row.1)) := by
      apply step_value e fq 56 2 (by decide) (by decide) qp _ rfl .x10 _ (by decide)
      · exact observedPlain qp (fun _ => rfl)
      · let z := staged l.actualEntry q 56 2
        have readR : (rX_bits (r 5)).run z = .ok (s.layout.stream row.1) z :=
          read5 (read_staged readP (by decide))
        change (execute_RTYPE (r 5) (r 0) (r 10) .ADD).run z = _
        simp only [execute_RTYPE, run_bind, read0, readR, run_pure, RETIRE_SUCCESS]
        rw [show (0 : Word) + s.layout.stream row.1 = s.layout.stream row.1 from BitVec.zero_add _]
        rfl
    simpa [selectAt, h] using append first (append next' last)

theorem jumpTarget (base : Baseline.Address) (i j : Nat) (delta : BitVec 21)
    (sum : BitVec.ofNat 64 i + sign_extend (m := 64) delta = BitVec.ofNat 64 j) :
    address base i + sign_extend (m := 64) delta = address base j := by
  simp only [address, BitVec.add_assoc, sum]

theorem followLink {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) (row : Flag) (next : Option Flag)
    (pc : m.regs.get? .PC = some (address l.actualEntry 58))
    (ptr : m.regs.get? .x5 = some (s.layout.stream row.1))
    (domain : address (s.layout.stream row.1) nextOffset ∈ readAddresses (key l s))
    (link : liveWord s m (address (s.layout.stream row.1) nextOffset) = linkWord next) :
    let a := update l.actualEntry m 58 4 .x16 (linkWord next)
    Executes [readAt l.actualEntry 58 4 (address (s.layout.stream row.1) nextOffset),
      plain l.actualEntry 62 2] m (jump l.actualEntry a 38) := by
  intro a
  have first : Executes [readAt l.actualEntry 58 4 (address (s.layout.stream row.1) nextOffset)] m a := by
    apply loadStep e fr 58 4 (by decide) (by decide) pc (r 5) (r 16) 24
      .x16 (by decide) _ _ rfl domain rfl (read5 ptr) (read5 (read_staged ptr (by decide))) (linkWord next)
    change (wX_bits (r 16) (liveWord s m (address (s.layout.stream row.1) nextOffset))).run _ = _
    rw [link]
    rfl
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x16 _ (by simp [ScratchRegister])
  have ap : a.regs.get? .PC = some (address l.actualEntry 62) := by id_regs
  exact append first (jumpStep e fa 62 38 2 (by decide) (by decide) (by decide)
    ap (-24) (jumpTarget _ _ _ _ (by decide)) rfl)

theorem scanList {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} {opened : Nat} (fr : ResidentFrame s.footprint s.machine m)
    (pc : m.regs.get? .PC = some (address l.actualEntry 38))
    (regs : LoopRegs m s.layout s.input.server opened s.input.peerLimit.val)
    (links : List Flag) (old : Option Nat)
    (inTable : ∀ row ∈ links, row.1 < s.layout.streamCount)
    (domains : Domains (key l s) links)
    (cursor : m.regs.get? .x16 = some (linkWord links.head?))
    (selected : m.regs.get? .x10 = some (selectedAddress s.layout old))
    (image : ScanImage s m links) :
    ∃ t, Executes (scanTrace l.actualEntry s.layout links) m t ∧
      t.regs.get? .PC = some (address l.actualEntry 64) ∧
      t.regs.get? .x10 = some (selectedAddress s.layout (scan old links)) ∧
      ResidentFrame s.footprint s.machine t ∧ t.mem = m.mem ∧
      LoopRegs t s.layout s.input.server opened s.input.peerLimit.val := by
  induction links generalizing m old with
  | nil =>
    let t := jump l.actualEntry m 64
    have walk : Executes [plain l.actualEntry 38 4] m t := by
      simpa using testLink e fr pc noID cursor regs.sentinel
    obtain ⟨biased, table, count, peer, role, stride, sentinel⟩ := regs
    exact ⟨t, walk, by id_regs, by id_regs, jumpFrame fr 64, rfl, by constructor <;> id_regs⟩
  | cons row rest ih =>
    obtain ⟨pending, nextWord, tailImage⟩ := image
    have member : row ∈ row :: rest := List.mem_cons_self
    have cur : m.regs.get? .x16 = some (BitVec.ofNat 64 row.1) := cursor
    have ne := linkNotNone e.wellFormed (inTable row member)
    let a := jump l.actualEntry m 42
    have wa : Executes [plain l.actualEntry 38 4] m a := by
      simpa [ne] using testLink e fr pc _ cur regs.sentinel
    have fa : ResidentFrame s.footprint s.machine a := jumpFrame fr 42
    let p := update l.actualEntry a 42 4 .x5 (BitVec.ofNat 64 row.1 * 352)
    let q := update l.actualEntry p 46 2 .x5 (s.layout.stream row.1)
    obtain ⟨biased, table, count, peer, role, stride, sentinel⟩ := regs
    have wq : Executes [plain l.actualEntry 42 4, plain l.actualEntry 46 2] a q :=
      strideAddress e fa row.1 (by id_regs) (by id_regs) (by id_regs) (by id_regs)
    have fp : ResidentFrame s.footprint s.machine p := updateFrame fa .x5 _ (by simp [ScratchRegister])
    have fq : ResidentFrame s.footprint s.machine q := updateFrame fp .x5 _ (by simp [ScratchRegister])
    let r := update l.actualEntry q 48 4 .x6 (liveWord s q (s.layout.idWord row.1))
    let y := selectAt l.actualEntry r (s.layout.stream row.1) row.2
    have wy : Executes ([readAt l.actualEntry 48 4 (s.layout.idWord row.1), plain l.actualEntry 52 4] ++
        (if row.2 then [plain l.actualEntry 56 2] else [])) q y :=
      selectStep e fq row (by id_regs) (by id_regs) (by id_regs) (domains.id row member) pending
    have fr' : ResidentFrame s.footprint s.machine r := updateFrame fq .x6 _ (by simp [ScratchRegister])
    have fy : ResidentFrame s.footprint s.machine y := by
      cases bit : row.2
      · exact show ResidentFrame s.footprint s.machine (selectAt _ _ _ _) by
          rw [selectAt, bit]; exact jumpFrame fr' 58
      · exact show ResidentFrame s.footprint s.machine (selectAt _ _ _ _) by
          rw [selectAt, bit]
          exact updateFrame (jumpFrame fr' 56) .x10 _ (by simp [ScratchRegister])
    have py : y.regs.get? .PC = some (address l.actualEntry 58) := by
      cases bit : row.2 <;> simp only [y, selectAt, bit, Bool.false_eq_true, if_false, if_true] <;> id_regs
    have ptr : y.regs.get? .x5 = some (s.layout.stream row.1) := by
      cases bit : row.2 <;> simp only [y, selectAt, bit, Bool.false_eq_true, if_false, if_true] <;> id_regs
    have my : y.mem = m.mem := by
      cases bit : row.2 <;> simp only [y, selectAt, bit, Bool.false_eq_true, if_false, if_true] <;> rfl
    let z := update l.actualEntry y 58 4 .x16 (linkWord rest.head?)
    let w := jump l.actualEntry z 38
    have ww : Executes [readAt l.actualEntry 58 4 (address (s.layout.stream row.1) nextOffset),
      plain l.actualEntry 62 2] y w :=
      followLink e fy row rest.head? py ptr (domains.next row member) (by rw [liveWord_mem my]; exact nextWord)
    have fz : ResidentFrame s.footprint s.machine z := updateFrame fy .x16 _ (by simp [ScratchRegister])
    have fw : ResidentFrame s.footprint s.machine w := jumpFrame fz 38
    let new := (pendingSlot row).or old
    have chosen : w.regs.get? .x10 = some (selectedAddress s.layout new) := by
      cases bit : row.2 <;>
        simp only [w, z, y, selectAt, bit, Bool.false_eq_true, if_false, if_true, new, pendingSlot,
          Option.or, selectedAddress] <;> id_regs
    have regsW : LoopRegs w s.layout s.input.server opened s.input.peerLimit.val := by
      constructor <;> cases bit : row.2 <;>
        simp only [w, z, y, selectAt, bit, Bool.false_eq_true, if_false, if_true] <;> id_regs
    have domainsTail : Domains (key l s) rest :=
      ⟨fun v h => domains.id v (List.mem_cons_of_mem row h),
        fun v h => domains.next v (List.mem_cons_of_mem row h),
        fun v h => domains.pending v (List.mem_cons_of_mem row h)⟩
    have mw : w.mem = m.mem := my
    obtain ⟨t, run, pct, sel, ft, mt, rt⟩ := ih fw (by id_regs) regsW new
      (fun v hv => inTable v (List.mem_cons_of_mem row hv)) domainsTail
      (by id_regs) chosen (scanImage_mem mw tailImage)
    refine ⟨t, ?_, pct, sel, ft, mt.trans mw, rt⟩
    simpa only [scanTrace, List.flatMap_cons, rowTrace, List.append_assoc] using
      append wa (append wq (append wy (append ww run)))

end Quic.AssignIDs.RISCV64
