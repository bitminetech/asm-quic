import Proofs.QuicRangesAddX86Insert

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

def overlapSetupTrace (base cursor : Val) : List Obs :=
  [siteObservation base 87 3, siteObservation base 90 4,
    siteObservation base 94 4 [⟨.read, cursor+8, 8⟩], siteObservation base 98 3,
    siteObservation base 101 4, siteObservation base 105 4]

def overlapDispatchTrace (base cursor : Val) (exhausted : Bool) : List Obs :=
  [siteObservation base 109 3, siteObservation base 112 2] ++
    if exhausted then [] else [siteObservation base 114 3 [⟨.read, cursor, 8⟩], siteObservation base 117 2]

def overlapNextTrace (base cursor : Val) : List Obs :=
  [siteObservation base 119 4 [⟨.read, cursor+8, 8⟩], siteObservation base 123 3,
    siteObservation base 126 4, siteObservation base 130 4, siteObservation base 134 2,
    siteObservation base 136 2]

def overlapPrefixTrace (base : Val) : Nat → Val → List Obs
  | 0, _ => []
  | n+1, cursor => (overlapDispatchTrace base cursor false ++ overlapNextTrace base cursor) ++
    overlapPrefixTrace base n (cursor+16)

def compactTestTrace (base : Val) (done pinned : Bool) : List Obs :=
  [siteObservation base 236 3, siteObservation base 239 2] ++
    if done then [] else
      [siteObservation base 241 3, siteObservation base 244 2] ++
        if pinned then [siteObservation base 246 4] else []

def compactMoveTrace (base src dst : Val) : List Obs :=
  [siteObservation base 250 3 [⟨.read, src, 8⟩], siteObservation base 253 3 [⟨.write, dst, 8⟩],
    siteObservation base 256 4 [⟨.read, src+8, 8⟩], siteObservation base 260 4 [⟨.write, dst+8, 8⟩],
    siteObservation base 264 4, siteObservation base 268 4, siteObservation base 272 2]

def compactLoopTrace (base list : Val) : Nat → Nat → Nat → List Obs
  | 0, _, _ => compactTestTrace base true false
  | n+1, dst, src =>
    let past := dst+n+1
    let i := min src (past-1)
    let slot (j : Nat) := BitVec.ofNat 64 (RangesRemove.slotAddress list.toNat j)
    (compactTestTrace base false (decide (src = past)) ++ compactMoveTrace base (slot i) (slot dst)) ++
      compactLoopTrace base list n (dst+1) (i+1)

def compactEntryTrace (base : Val) : List Obs :=
  [siteObservation base 227 4, siteObservation base 231 3, siteObservation base 234 2]

def compactSetupTrace (base list : Val) (first past count : Nat) : List Obs :=
  compactEntryTrace base ++
    if first+1 = past then [] else compactLoopTrace base list (count-(first+1)) (first+1) past

def compactFinalTrace (base list stack : Val) (first past count : Nat) : List Obs :=
  compactSetupTrace base list first past count ++
    successTrace base list (BitVec.ofNat 64 (RangesRemove.slotAddress list.toNat first)) stack

def lower (a b : Val) : Val := if a.toNat < b.toNat then a else b

def upper (a b : Val) : Val := if b.toNat < a.toNat then a else b

theorem carry_sub (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

/-- Initial coalescing selects the hull of the candidate and incoming interval. -/
theorem overlap_setup (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 87) (live : s.ms = none)
    (apart : ∀ off ∈ ([87, 90, 94, 98, 101, 105] : List Nat), address base off ≠ cont) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 ∧ trace = overlapSetupTrace base s.regs.rcx ∧
      t.rip = address base 109 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rsi := lower s.regs.r10 s.regs.rsi
        rdx := upper (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rdx
        r9 := s.regs.rcx + 16
        r11 := s.mem.readSize .q (s.regs.rcx + 8)} := by
  let p90 := {s with
    flags := Flags.sub .q s.regs.r10 s.regs.rsi s.flags
    rip := address base 90}
  let p94 := {p90 with
    regs := {s.regs with rsi := lower s.regs.r10 s.regs.rsi}
    rip := address base 94}
  let p98 := {p94 with
    regs := {p94.regs with r11 := s.mem.readSize .q (s.regs.rcx + 8)}
    rip := address base 98}
  let p101 := {p98 with
    flags := Flags.sub .q p98.regs.r11 p98.regs.rdx p98.flags
    rip := address base 101}
  let p105 := {p101 with
    regs := {p101.regs with rdx := upper p101.regs.r11 p101.regs.rdx}
    rip := address base 105}
  let t := {p105 with
    regs := {p105.regs with r9 := s.regs.rcx + 16}
    rip := address base 109}
  have bTest : Cc.eval .b p90.flags = decide (s.regs.r10.toNat < s.regs.rsi.toNat) :=
    carry_sub _ _ _
  have aTest : Cc.eval .a p101.flags = decide (p101.regs.rdx.toNat < p101.regs.r11.toNat) :=
    above_sub _ _ _
  have eq90 : step ⟨.cmov .b .q .rsi (.reg .r10), 4⟩ p90 = p94 := by
    rw [cmov_reg p90 live .b .rsi .r10 4, bTest, show p90.rip = address base 90 from rfl,
      address_next base 90 4]
    by_cases h : s.regs.r10.toNat < s.regs.rsi.toNat
    · rw [if_pos (decide_eq_true h)]
      change {p94 with regs := s.regs.set .rsi s.regs.r10} = p94
      simp [p94, lower, h, Regs.set]
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact h)]
      change {p90 with rip := address base 94} = p94
      simp [p94, p90, lower, h]
  have eq101 : step ⟨.cmov .a .q .rdx (.reg .r11), 4⟩ p101 = p105 := by
    rw [cmov_reg p101 live .a .rdx .r11 4, aTest, show p101.rip = address base 101 from rfl,
      address_next base 101 4]
    by_cases h : p101.regs.rdx.toNat < p101.regs.r11.toNat
    · rw [if_pos (decide_eq_true h)]
      simp [p105, upper, h, Regs.get, Regs.set]
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact h)]
      simp [p105, upper, h]
  have step87 := at_step loaded pc live (pc ▸ apart 87 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 87) = some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩)
  rw [cmp_regs s live .r10 .rsi 3, pc, address_next base 87 3] at step87
  change transition base cont s _ p90 at step87
  have step90 := at_step (off := 90) (s := p90) loaded rfl live (apart 90 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 90) = some ⟨.cmov .b .q .rsi (.reg .r10), 4⟩)
  rw [eq90] at step90
  change transition base cont p90 _ p94 at step90
  have step94 := at_step (off := 94) (s := p94) loaded rfl live (apart 94 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 94) = some ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 8}), 4⟩)
  rw [load_q p94 live .r11 .rcx 8 4,
    show p94.rip = address base 94 from rfl, address_next base 94 4] at step94
  change transition base cont p94 _ p98 at step94
  have step98 := at_step (off := 98) (s := p98) loaded rfl live (apart 98 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 98) = some ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩)
  rw [cmp_regs p98 live .r11 .rdx 3,
    show p98.rip = address base 98 from rfl, address_next base 98 3] at step98
  change transition base cont p98 _ p101 at step98
  have step101 := at_step (off := 101) (s := p101) loaded rfl live (apart 101 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 101) = some ⟨.cmov .a .q .rdx (.reg .r11), 4⟩)
  rw [eq101] at step101
  change transition base cont p101 _ p105 at step101
  have step105 := at_step (off := 105) (s := p105) loaded rfl live (apart 105 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 105) = some ⟨.lea .q .r9 {base := some .rcx, disp := 16}, 4⟩)
  rw [lea_offset p105 live .r9 .rcx 16 4,
    show p105.rip = address base 105 from rfl, address_next base 105 4] at step105
  change transition base cont p105 _ t at step105
  refine ⟨t, _, .next step87 (.next step90 (.next step94 (.next step98
    (.next step101 (.next step105 (.nil _)))))), rfl, ?_, rfl, live, rfl, rfl⟩
  simp [overlapSetupTrace, siteObservation, observe, operandAddress, Ea.addr, Ea.offset, Regs.get,
    Size.bytes, pc, p90, p94, p98, p101, p105]

/-- The overlap scan either stops at compaction or reads the next touching row. -/
theorem overlap_dispatch (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 109) (live : s.ms = none)
    (apart : ∀ off ∈ ([109, 112, 114, 117] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 227) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 4 ∧
      trace = overlapDispatchTrace base s.regs.r9 (decide (s.regs.r9 = s.regs.r8)) ∧
      t.rip = address base (if s.regs.r9 = s.regs.r8 ∨ s.regs.rdx.toNat <
        (s.mem.readSize .q s.regs.r9).toNat then 227 else 119) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  let p112 := {s with
    flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags
    rip := address base 112}
  let p114 := {p112 with rip := address base 114}
  let p117 := {p114 with
    flags := Flags.sub .q (s.mem.readSize .q s.regs.r9) s.regs.rdx p114.flags
    rip := address base 117}
  have step109 := at_step loaded pc live (pc ▸ apart 109 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 109) =
      some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩)
  rw [cmp_regs s live .r9 .r8 3, pc, address_next base 109 3] at step109
  change transition base cont s _ p112 at step109
  have step112 := at_step (off := 112) (s := p112) loaded rfl live (apart 112 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 112) = some ⟨.jcc .e 113, 2⟩)
  by_cases last : s.regs.r9 = s.regs.r8
  · have yes : Cc.eval .e p112.flags = true := by simp [p112, Cc.eval, zf_sub, last]
    have dst : p112.rip + BitVec.ofNat 64 2 + 113 = address base 227 := by
      change address base 112 + BitVec.ofNat 64 2 + 113 = _
      rw [address_next base 112 2]
      exact address_next base 114 113
    rw [branch_taken p112 live .e 113 2 _ yes dst canon] at step112
    refine ⟨_, _, .next step109 (.next step112 (.nil _)), by change 2 ≤ 4; decide,
      ?_, by rw [if_pos (Or.inl last)], live, rfl, rfl⟩
    simp [overlapDispatchTrace, last, observe, siteObservation, operandAddress, pc, p112]
  have no : Cc.eval .e p112.flags = false := by simp [p112, Cc.eval, zf_sub, last]
  rw [branch_skipped p112 live .e 113 2 _ no (address_next base 112 2)] at step112
  change transition base cont p112 _ p114 at step112
  have step114 := at_step (off := 114) (s := p114) loaded rfl live (apart 114 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 114) =
      some ⟨.bin .cmp .q (.mem {base := some .r9}) (.reg .rdx), 3⟩)
  rw [cmp_mem_reg p114 live .r9 .rdx 0 3, show p114.rip = address base 114 from rfl,
    address_next base 114 3,
    show p114.regs.get .r9 + (0 : Val) = p114.regs.get .r9 from BitVec.add_zero _] at step114
  change transition base cont p114 _ p117 at step114
  have step117 := at_step (off := 117) (s := p117) loaded rfl live (apart 117 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 117) = some ⟨.jcc .a 108, 2⟩)
  have test : Cc.eval .a p117.flags = decide (s.regs.rdx.toNat <
      (s.mem.readSize .q s.regs.r9).toNat) := above_sub _ _ _
  by_cases done : s.regs.rdx.toNat < (s.mem.readSize .q s.regs.r9).toNat
  · have dst : p117.rip + BitVec.ofNat 64 2 + 108 = address base 227 := by
      change address base 117 + BitVec.ofNat 64 2 + 108 = _
      rw [address_next base 117 2]
      exact address_next base 119 108
    rw [branch_taken p117 live .a 108 2 _ (test.trans (decide_eq_true done)) dst canon] at step117
    refine ⟨_, _, .next step109 (.next step112 (.next step114 (.next step117 (.nil _)))),
      by change 4 ≤ 4; decide, ?_, by rw [if_pos (Or.inr done)], live, rfl, rfl⟩
    simp [overlapDispatchTrace, last, observe, siteObservation, operandAddress, Ea.addr, Ea.offset, Regs.get,
      pc, p112, p114, p117, Size.bytes]
  · rw [branch_skipped p117 live .a 108 2 _ (test.trans (decide_eq_false done))
      (address_next base 117 2)] at step117
    refine ⟨_, _, .next step109 (.next step112 (.next step114 (.next step117 (.nil _)))),
      by change 4 ≤ 4; decide, ?_, by rw [if_neg (fun h => h.elim last done)], live, rfl, rfl⟩
    simp [overlapDispatchTrace, last, observe, siteObservation, operandAddress, Ea.addr, Ea.offset, Regs.get,
      pc, p112, p114, p117, Size.bytes]

/-- Accepting one more touching interval extends the hull and lowers the count. -/
theorem overlap_next (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 119) (live : s.ms = none)
    (apart : ∀ off ∈ ([119, 123, 126, 130, 134, 136] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 109) = true)
    (positive : 0 < s.regs.rax.toNat) (small : s.regs.rax.toNat ≤ 6) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 ∧ trace = overlapNextTrace base s.regs.r9 ∧
      t.rip = address base 109 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rdx := upper (s.mem.readSize .q (s.regs.r9 + 8)) s.regs.rdx
        rax := s.regs.rax - 1
        r9 := s.regs.r9 + 16
        r11 := s.mem.readSize .q (s.regs.r9 + 8)} := by
  let stop := s.mem.readSize .q (s.regs.r9 + 8)
  let p123 := {s with regs := {s.regs with r11 := stop}, rip := address base 123}
  let p126 := {p123 with
    flags := Flags.sub .q stop s.regs.rdx s.flags
    rip := address base 126}
  let p130 := {p126 with
    regs := {p126.regs with rdx := upper stop s.regs.rdx}
    rip := address base 130}
  let p134 := {p130 with
    flags := Flags.add .q s.regs.r9 16 p130.flags
    regs := {p130.regs with r9 := s.regs.r9 + 16}
    rip := address base 134}
  let p136 := {step ⟨.un .dec .d (.reg .rax), 2⟩ p134 with
    regs := {p134.regs with rax := s.regs.rax - 1}
    rip := address base 136}
  let t := {p136 with rip := address base 109}
  have test : Cc.eval .a p126.flags = decide (s.regs.rdx.toNat < stop.toNat) := above_sub _ _ _
  have eq126 : step ⟨.cmov .a .q .rdx (.reg .r11), 4⟩ p126 = p130 := by
    rw [cmov_reg p126 live .a .rdx .r11 4, test, show p126.rip = address base 126 from rfl,
      address_next base 126 4]
    by_cases h : s.regs.rdx.toNat < stop.toNat
    · rw [if_pos (decide_eq_true h)]
      simp [p130, p126, p123, upper, h, Regs.get, Regs.set]
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact h)]
      simp [p130, p126, p123, upper, h]
  have eq134 : step ⟨.un .dec .d (.reg .rax), 2⟩ p134 = p136 := by
    simp [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Size.mask, Flags.subResult, live, p134, p130, p126, p123, p136, address,
      BitVec.add_assoc]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, BitVec.toNat_sub]
    have dmask (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
      Nat.and_two_pow_sub_one_eq_mod x 32
    rw [dmask s.regs.rax.toNat, Nat.mod_eq_of_lt (by omega : s.regs.rax.toNat < 4294967296)]
    rw [show (18446744073709551615 + s.regs.rax.toNat) % 18446744073709551616 =
      s.regs.rax.toNat - 1 by omega]
    simp only [dmask, Nat.mod_eq_of_lt (by omega : s.regs.rax.toNat - 1 < 4294967296)]
  have live136 : p136.ms = none := by
    simp [p136, p134, p130, p126, p123, step, Cpu.stopped, Op.lockIllegal, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, live]
  have mem136 : p136.mem = s.mem := by
    simp [p136, p134, p130, p126, p123, step, Cpu.stopped, Op.lockIllegal, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, live]
  have step119 := at_step loaded pc live (pc ▸ apart 119 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 119) = some ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩)
  rw [load_q s live .r11 .r9 8 4, pc, address_next base 119 4] at step119
  change transition base cont s _ p123 at step119
  have step123 := at_step (off := 123) (s := p123) loaded rfl live (apart 123 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 123) = some ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩)
  rw [cmp_regs p123 live .r11 .rdx 3,
    show p123.rip = address base 123 from rfl, address_next base 123 3] at step123
  change transition base cont p123 _ p126 at step123
  have step126 := at_step (off := 126) (s := p126) loaded rfl live (apart 126 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 126) = some ⟨.cmov .a .q .rdx (.reg .r11), 4⟩)
  rw [eq126] at step126
  change transition base cont p126 _ p130 at step126
  have step130 := at_step (off := 130) (s := p130) loaded rfl live (apart 130 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 130) = some ⟨.bin .add .q (.reg .r9) (.imm 16), 4⟩)
  rw [add_imm p130 live .r9 16 4,
    show p130.rip = address base 130 from rfl, address_next base 130 4] at step130
  change transition base cont p130 _ p134 at step130
  have step134 := at_step (off := 134) (s := p134) loaded rfl live (apart 134 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 134) = some ⟨.un .dec .d (.reg .rax), 2⟩)
  rw [eq134] at step134
  change transition base cont p134 _ p136 at step134
  have step136 := at_step (off := 136) (s := p136) (mem136.symm ▸ loaded) rfl live136
    (apart 136 (by decide)) (by decide +kernel) (by decide +kernel :
      decode (image.drop 136) = some ⟨.jmp (.rel (-29)), 2⟩)
  have dst : p136.rip + BitVec.ofNat 64 2 + (-29) = address base 109 := by
    change (base + 136#64) + 2#64 + (-29) = base + 109#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [jump_rel p136 live136 (-29) 2 _ dst canon] at step136
  change transition base cont p136 _ t at step136
  refine ⟨t, _, .next step119 (.next step123 (.next step126 (.next step130
    (.next step134 (.next step136 (.nil _)))))), rfl, ?_, rfl, live136, mem136, rfl⟩
  simp [overlapNextTrace, siteObservation, observe, operandAddress, Ea.addr, Ea.offset, Regs.get,
    Size.bytes, pc, p123, p126, p130, p134, p136]

def extendStop (mem : Mem) : Nat → Val → Val → Val
  | 0, _, value => value
  | n + 1, ptr, value =>
    extendStop mem n (ptr + 16) (upper (mem.readSize .q (ptr + 8)) value)

private theorem ptr_next (p : Val) (i : Nat) :
    p + 16 + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [BitVec.add_assoc]
  change p + (BitVec.ofNat 64 16 + BitVec.ofNat 64 (16*i)) = _
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 16]

theorem upper_bound (a b : Val) : b.toNat ≤ (upper a b).toNat := by
  unfold upper
  split <;> omega

/-- Fetched coalescing advances over each further touching row and accumulates its endpoint. -/
theorem overlap_prefix (base cont : Val) (s : Cpu) (n : Nat)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 109) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (count : n ≤ s.regs.rax.toNat) (countBound : s.regs.rax.toNat ≤ 6)
    (active : ∀ i < n, s.regs.r9 + BitVec.ofNat 64 (16*i) ≠ s.regs.r8)
    (inside : ∀ i < n, (s.mem.readSize .q (s.regs.r9 + BitVec.ofNat 64 (16*i))).toNat ≤
      s.regs.rdx.toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 10 * n ∧ trace = overlapPrefixTrace base n s.regs.r9 ∧
      t.rip = address base 109 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rdx := extendStop s.mem n s.regs.r9 s.regs.rdx
        rax := s.regs.rax - BitVec.ofNat 64 n
        r9 := s.regs.r9 + BitVec.ofNat 64 (16*n)
        r11 := t.regs.r11} := by
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], .nil _, by decide, rfl, pc, live, rfl, ?_⟩
    change s.regs = {s.regs with
      rdx := s.regs.rdx
      rax := s.regs.rax - 0#64
      r9 := s.regs.r9 + 0#64
      r11 := s.regs.r11}
    simp
  | succ n ih =>
    obtain ⟨u, firstTest, tests, testLen, testShape, uPc, uLive, uMem, uRegs⟩ :=
      overlap_dispatch base cont s loaded pc live (bound _ (by decide +kernel))
        (canon 227 (by decide +kernel))
    have h0 : s.regs.r9 ≠ s.regs.r8 := by
      have h := active 0 (by omega)
      change s.regs.r9 + 0#64 ≠ s.regs.r8 at h
      simpa using h
    have h1 : ¬ s.regs.rdx.toNat < (s.mem.readSize .q s.regs.r9).toNat := by
      have h := inside 0 (by omega)
      change (s.mem.readSize .q (s.regs.r9 + 0#64)).toNat ≤ s.regs.rdx.toNat at h
      rw [BitVec.add_zero] at h
      exact Nat.not_lt_of_ge h
    rw [if_neg (fun h => h.elim h0 h1)] at uPc
    obtain ⟨v, extended, step, stepLen, stepShape, vPc, vLive, vMem, vRegs⟩ :=
      overlap_next base cont u (uMem.symm ▸ loaded) uPc uLive (bound _ (by decide +kernel))
        (canon 109 (by decide +kernel)) (by rw [uRegs]; omega) (by rwa [uRegs])
    have vMem' := vMem.trans uMem
    have vRegs' : v.regs = {s.regs with
        rdx := upper (s.mem.readSize .q (s.regs.r9 + 8)) s.regs.rdx
        rax := s.regs.rax - 1
        r9 := s.regs.r9 + 16
        r11 := s.mem.readSize .q (s.regs.r9 + 8)} := by rw [vRegs, uRegs, uMem]
    have vCount : v.regs.rax.toNat = s.regs.rax.toNat - 1 := by
      rw [vRegs']
      change (s.regs.rax - 1#64).toNat = _
      rw [BitVec.toNat_sub]
      change (18446744073709551615 + s.regs.rax.toNat) % 18446744073709551616 = s.regs.rax.toNat - 1
      omega
    have vBound : v.regs.rax.toNat ≤ 6 := by omega
    have vn : n ≤ v.regs.rax.toNat := by omega
    have activeTail (i : Nat) (hi : i < n) :
        v.regs.r9 + BitVec.ofNat 64 (16*i) ≠ v.regs.r8 := by
      rw [vRegs']
      change s.regs.r9 + 16 + BitVec.ofNat 64 (16*i) ≠ s.regs.r8
      rw [ptr_next]
      exact active (i+1) (by omega)
    have insideTail (i : Nat) (hi : i < n) :
        (v.mem.readSize .q (v.regs.r9 + BitVec.ofNat 64 (16*i))).toNat ≤ v.regs.rdx.toNat := by
      rw [vMem', vRegs']
      change (s.mem.readSize .q (s.regs.r9 + 16 + BitVec.ofNat 64 (16*i))).toNat ≤
        (upper (s.mem.readSize .q (s.regs.r9 + 8)) s.regs.rdx).toNat
      rw [ptr_next]
      exact Nat.le_trans (inside (i+1) (by omega)) (upper_bound _ _)
    obtain ⟨t, suffix, tail, tailLen, tailShape, endPc, endLive, endMem, endRegs⟩ :=
      ih v (vMem'.symm ▸ loaded) vPc vLive vn vBound activeTail insideTail
    refine ⟨t, _, chain_join (chain_join tests step) tail, ?_, ?_, endPc, endLive, endMem.trans vMem', ?_⟩
    · simp only [List.length_append]
      omega
    · rw [testShape, stepShape, tailShape, uRegs, vRegs', overlapPrefixTrace, decide_eq_false h0]
    · rw [endRegs, vRegs', vMem']
      rw [show s.regs.rax - 1 - BitVec.ofNat 64 n = s.regs.rax - BitVec.ofNat 64 (n+1) by
        rw [BitVec.ofNat_add]
        bv_omega]
      rw [ptr_next]
      rfl

/-- Compaction terminates at its end or when the source already equals the destination. -/
theorem compact_loop_dispatch (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 236) (live : s.ms = none)
    (apart : ∀ off ∈ ([236, 239, 241, 244, 246] : List Nat), address base off ≠ cont)
    (canon : ∀ off ∈ ([250, 274] : List Nat), canonical (address base off) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 5 ∧
      trace = compactTestTrace base (decide (s.regs.r10 = s.regs.r8)) (decide (s.regs.r9 = s.regs.r8)) ∧
      t.ms = none ∧ t.mem = s.mem ∧
      (if s.regs.r10 = s.regs.r8 then
        t.rip = address base 274 ∧ t.regs = s.regs
      else t.rip = address base 250 ∧ t.regs = {s.regs with
        r9 := if s.regs.r9 = s.regs.r8 then s.regs.r9 - 16 else s.regs.r9}) := by
  let p239 := {s with
    flags := Flags.sub .q s.regs.r10 s.regs.r8 s.flags
    rip := address base 239}
  let p241 := {p239 with rip := address base 241}
  let p244 := {p241 with
    flags := Flags.sub .q s.regs.r9 s.regs.r8 p241.flags
    rip := address base 244}
  let p246 := {p244 with rip := address base 246}
  let pinned := {p246 with
    regs := {s.regs with r9 := s.regs.r9 - 16}
    flags := Flags.sub .q s.regs.r9 16 p246.flags
    rip := address base 250}
  have step236 := at_step loaded pc live (pc ▸ apart 236 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 236) =
      some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩)
  rw [cmp_regs s live .r10 .r8 3, pc,
    address_next base 236 3] at step236
  change transition base cont s _ p239 at step236
  have step239 := at_step (off := 239) (s := p239) loaded rfl live (apart 239 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 239) = some ⟨.jcc .e 33, 2⟩)
  by_cases done : s.regs.r10 = s.regs.r8
  · have yes : Cc.eval .e p239.flags = true := by simp [p239, Cc.eval, zf_sub, done]
    have dst : p239.rip + BitVec.ofNat 64 2 + 33 = address base 274 := by
      change address base 239 + BitVec.ofNat 64 2 + 33 = _
      rw [address_next base 239 2]
      exact address_next base 241 33
    rw [branch_taken p239 live .e 33 2 _ yes dst (canon 274 (by decide))] at step239
    refine ⟨_, _, .next step236 (.next step239 (.nil _)),
      by change 2 ≤ 5; decide, ?_, live, rfl, by rw [if_pos done]; exact ⟨rfl, rfl⟩⟩
    simp [compactTestTrace, done, observe, siteObservation, operandAddress, pc, p239]
  have notEnd : Cc.eval .e p239.flags = false := by simp [p239, Cc.eval, zf_sub, done]
  rw [branch_skipped p239 live .e 33 2 _ notEnd (address_next base 239 2)] at step239
  change transition base cont p239 _ p241 at step239
  have step241 := at_step (off := 241) (s := p241) loaded rfl live (apart 241 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 241) =
      some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩)
  rw [cmp_regs p241 live .r9 .r8 3, show p241.rip = address base 241 from rfl,
    address_next base 241 3] at step241
  change transition base cont p241 _ p244 at step241
  have step244 := at_step (off := 244) (s := p244) loaded rfl live (apart 244 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 244) = some ⟨.jcc .ne 4, 2⟩)
  by_cases sourceEnd : s.regs.r9 = s.regs.r8
  · have noJump : Cc.eval .ne p244.flags = false := by simp [p244, Cc.eval, zf_sub, sourceEnd]
    rw [branch_skipped p244 live .ne 4 2 _ noJump (address_next base 244 2)] at step244
    change transition base cont p244 _ p246 at step244
    have step246 := at_step (off := 246) (s := p246) loaded rfl live (apart 246 (by decide))
      (by decide +kernel) (by decide +kernel : decode (image.drop 246) =
        some ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩)
    have eq246 : step ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩ p246 = pinned := by
      rw [sub_imm p246 live .r9 16 4, show p246.rip = address base 246 from rfl,
        address_next base 246 4]
      rfl
    rw [eq246] at step246
    refine ⟨pinned, _, .next step236 (.next step239
      (.next step241 (.next step244 (.next step246 (.nil _))))), by change 5 ≤ 5; decide,
      ?_, live, rfl, ?_⟩
    · simp [compactTestTrace, done, sourceEnd, observe, siteObservation, operandAddress,
        pc, p239, p241, p244, p246]
    · rw [if_neg done, if_pos sourceEnd]
      exact ⟨rfl, rfl⟩
  · have jump : Cc.eval .ne p244.flags = true := by simp [p244, Cc.eval, zf_sub, sourceEnd]
    have dst : p244.rip + BitVec.ofNat 64 2 + 4 = address base 250 := by
      change address base 244 + BitVec.ofNat 64 2 + 4 = _
      rw [address_next base 244 2]
      exact address_next base 246 4
    rw [branch_taken p244 live .ne 4 2 _ jump dst (canon 250 (by decide))] at step244
    refine ⟨_, _, .next step236 (.next step239
      (.next step241 (.next step244 (.nil _)))), by change 4 ≤ 5; decide, ?_, live, rfl, ?_⟩
    · simp [compactTestTrace, done, sourceEnd, observe, siteObservation, operandAddress,
        pc, p239, p241, p244]
    · rw [if_neg done, if_neg sourceEnd]
      exact ⟨rfl, rfl⟩

/-- Compaction terminates at its end or when the source already equals the destination. -/
theorem compact_dispatch (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 231) (live : s.ms = none)
    (apart : ∀ off ∈ ([231, 234, 236, 239, 241, 244, 246] : List Nat), address base off ≠ cont)
    (canon : ∀ off ∈ ([250, 274] : List Nat), canonical (address base off) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 7 ∧
      t.ms = none ∧ t.mem = s.mem ∧
      (if s.regs.r10 = s.regs.r9 ∨ s.regs.r10 = s.regs.r8 then
        t.rip = address base 274 ∧ t.regs = s.regs
      else t.rip = address base 250 ∧ t.regs = {s.regs with
        r9 := if s.regs.r9 = s.regs.r8 then s.regs.r9 - 16 else s.regs.r9}) := by
  let p234 := {s with
    flags := Flags.sub .q s.regs.r10 s.regs.r9 s.flags
    rip := address base 234}
  let p236 := {p234 with rip := address base 236}
  have step231 := at_step loaded pc live (pc ▸ apart 231 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 231) =
      some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩)
  rw [cmp_regs s live .r10 .r9 3, pc, address_next base 231 3] at step231
  change transition base cont s _ p234 at step231
  have step234 := at_step (off := 234) (s := p234) loaded rfl live (apart 234 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 234) = some ⟨.jcc .e 38, 2⟩)
  by_cases same : s.regs.r10 = s.regs.r9
  · have yes : Cc.eval .e p234.flags = true := by simp [p234, Cc.eval, zf_sub, same]
    have dst : p234.rip + BitVec.ofNat 64 2 + 38 = address base 274 := by
      change address base 234 + BitVec.ofNat 64 2 + 38 = _
      rw [address_next base 234 2]
      exact address_next base 236 38
    rw [branch_taken p234 live .e 38 2 _ yes dst (canon 274 (by decide))] at step234
    exact ⟨_, _, .next step231 (.next step234 (.nil _)), by change 2 ≤ 7; decide, live, rfl,
      by rw [if_pos (Or.inl same)]; exact ⟨rfl, rfl⟩⟩
  have no : Cc.eval .e p234.flags = false := by simp [p234, Cc.eval, zf_sub, same]
  rw [branch_skipped p234 live .e 38 2 _ no (address_next base 234 2)] at step234
  change transition base cont p234 _ p236 at step234
  have sites : ∀ off ∈ ([236, 239, 241, 244, 246] : List Nat), address base off ≠ cont := by
    intro off member
    apply apart
    simp at member ⊢
    omega
  obtain ⟨t, rest, run, len, _, running, bytes, branch⟩ :=
    compact_loop_dispatch base cont p236 loaded rfl live sites canon
  refine ⟨t, _, .next step231 (.next step234 run), ?_, running, bytes, ?_⟩
  · simp only [List.length_cons]
    omega
  · by_cases done : s.regs.r10 = s.regs.r8
    · rw [if_pos (Or.inr done)]
      simpa only [show p236.regs = s.regs from rfl, if_pos done] using branch
    · rw [if_neg (fun h => h.elim same done)]
      simpa only [show p236.regs = s.regs from rfl, if_neg done] using branch

set_option maxHeartbeats 1000000 in
/-- A fetched forward move copies the selected slot and advances both cursors. -/
theorem compact_move (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 250) (live : s.ms = none)
    (apart : ∀ off ∈ ([250, 253, 256, 260, 264, 268, 272] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 236) = true) :
    let lo := s.mem.readSize .q s.regs.r9
    let hi := s.mem.readSize .q (s.regs.r9 + 8)
    let m1 := s.mem.writeSize .q s.regs.r10 lo
    let m2 := m1.writeSize .q (s.regs.r10 + 8) hi
    HasImage base m1 → HasImage base m2 → m1.readSize .q (s.regs.r9 + 8) = hi →
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 7 ∧ trace = compactMoveTrace base s.regs.r9 s.regs.r10 ∧
      t.rip = address base 236 ∧ t.ms = none ∧ t.mem = m2 ∧
      t.regs = {s.regs with
        r9 := s.regs.r9 + 16
        r10 := s.regs.r10 + 16
        r11 := hi} := by
  dsimp only
  intro loaded1 loaded2 high
  let lo := s.mem.readSize .q s.regs.r9
  let hi := s.mem.readSize .q (s.regs.r9 + 8)
  let p253 := {s with regs := {s.regs with r11 := lo}, rip := address base 253}
  let p256 := {p253 with mem := s.mem.writeSize .q s.regs.r10 lo, rip := address base 256}
  let p260 := {p256 with regs := {s.regs with r11 := hi}, rip := address base 260}
  let p264 := {p260 with mem := p260.mem.writeSize .q (s.regs.r10 + 8) hi, rip := address base 264}
  let p268 := {p264 with
    flags := Flags.add .q s.regs.r9 16 p264.flags
    regs := {p264.regs with r9 := s.regs.r9 + 16}
    rip := address base 268}
  let p272 := {p268 with
    flags := Flags.add .q s.regs.r10 16 p268.flags
    regs := {p268.regs with r10 := s.regs.r10 + 16}
    rip := address base 272}
  let t := {p272 with rip := address base 236}
  have step250 := at_step loaded pc live (pc ▸ apart 250 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 250) = some ⟨.mov .q (.reg .r11) (.mem {base := some .r9}), 3⟩)
  rw [load_q s live .r11 .r9 0 3, pc, address_next base 250 3,
    show s.regs.get .r9 + (0 : Val) = s.regs.get .r9 from BitVec.add_zero _] at step250
  change transition base cont s _ p253 at step250
  have step253 := at_step (off := 253) (s := p253) loaded rfl live (apart 253 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 253) = some ⟨.mov .q (.mem {base := some .r10}) (.reg .r11), 3⟩)
  rw [store_q p253 live .r10 .r11 0 3,
    show p253.rip = address base 253 from rfl, address_next base 253 3,
    show p253.regs.get .r10 + (0 : Val) = p253.regs.get .r10 from BitVec.add_zero _] at step253
  change transition base cont p253 _ p256 at step253
  have highValue : p256.mem.readSize .q (p256.regs.get .r9 + 8) = hi := high
  have step256 := at_step (off := 256) (s := p256) loaded1 rfl live (apart 256 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 256) = some ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩)
  rw [load_q p256 live .r11 .r9 8 4,
    show p256.rip = address base 256 from rfl, address_next base 256 4, highValue] at step256
  change transition base cont p256 _ p260 at step256
  have step260 := at_step (off := 260) (s := p260) loaded1 rfl live (apart 260 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 260) = some ⟨.mov .q (.mem {base := some .r10, disp := 8}) (.reg .r11), 4⟩)
  rw [store_q p260 live .r10 .r11 8 4,
    show p260.rip = address base 260 from rfl, address_next base 260 4] at step260
  change transition base cont p260 _ p264 at step260
  have step264 := at_step (off := 264) (s := p264) loaded2 rfl live (apart 264 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 264) = some ⟨.bin .add .q (.reg .r9) (.imm 16), 4⟩)
  rw [add_imm p264 live .r9 16 4,
    show p264.rip = address base 264 from rfl, address_next base 264 4] at step264
  change transition base cont p264 _ p268 at step264
  have step268 := at_step (off := 268) (s := p268) loaded2 rfl live (apart 268 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 268) = some ⟨.bin .add .q (.reg .r10) (.imm 16), 4⟩)
  rw [add_imm p268 live .r10 16 4,
    show p268.rip = address base 268 from rfl, address_next base 268 4] at step268
  change transition base cont p268 _ p272 at step268
  have step272 := at_step (off := 272) (s := p272) loaded2 rfl live (apart 272 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 272) = some ⟨.jmp (.rel (-38)), 2⟩)
  have dst : p272.rip + BitVec.ofNat 64 2 + (-38) = address base 236 := by
    change (base + 272#64) + 2#64 + (-38) = base + 236#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [jump_rel p272 live (-38) 2 _ dst canon] at step272
  change transition base cont p272 _ t at step272
  refine ⟨t, _, .next step250 (.next step253 (.next step256 (.next step260 (.next step264
    (.next step268 (.next step272 (.nil _))))))), rfl, ?_, rfl, live, rfl, rfl⟩
  simp [compactMoveTrace, siteObservation, observe, operandAddress, Ea.addr, Ea.offset, Regs.get, Size.bytes,
    pc, p253, p256, p260, p264, p268, p272]

def compactBytes (before : ByteMemory) (target source past : Nat) : ByteMemory :=
  fun a => if target ≤ a ∧ a < past then
    before (min (source + 16 * ((a - target) / 16)) (past - 16) + (a - target) % 16)
  else before a

theorem compact_same_cursor (before : ByteMemory) (target n : Nat) :
    compactBytes before target target (target + 16 * n) = before := by
  funext a
  unfold compactBytes
  by_cases within : target ≤ a ∧ a < target + 16 * n
  · rw [if_pos within]
    have chosen : target + 16 * ((a - target) / 16) ≤ target + 16 * n - 16 := by omega
    rw [Nat.min_eq_left chosen]
    apply congrArg before
    omega
  · rw [if_neg within]

/-- Forward compaction composes a slot copy with the unprocessed suffix. -/
theorem compact_copy_compose (before copied : ByteMemory) (target source past : Nat)
    (targetSlot : target + 16 ≤ past) (beforeSource : target + 16 ≤ source)
    (aligned : ∃ slots : Nat, past = target + 16 * slots)
    (one : copied = fun a => if target ≤ a ∧ a < target + 16 then
      before (min source (past - 16) + (a - target)) else before a) :
    compactBytes copied (target + 16) (min source (past - 16) + 16) past =
      compactBytes before target source past := by
  subst copied
  funext a
  unfold compactBytes
  by_cases first : target ≤ a ∧ a < target + 16
  · have all : target ≤ a ∧ a < past := by omega
    have outside : ¬ (target + 16 ≤ a ∧ a < past) := by omega
    have idx : (a - target) / 16 = 0 := by omega
    have byte : (a - target) % 16 = a-target := by omega
    simp only [if_neg outside, if_pos first, if_pos all, idx, byte, Nat.mul_zero, Nat.add_zero]
  · by_cases later : target + 16 ≤ a ∧ a < past
    · have all : target ≤ a ∧ a < past := by omega
      have off : (a - target) / 16 = (a - (target + 16)) / 16 + 1 := by omega
      have byte : (a - target) % 16 = (a - (target + 16)) % 16 := by omega
      have sourceEq :
          min (min source (past - 16) + 16 + 16 * ((a - (target + 16))/16)) (past - 16) =
            min (source + 16 * ((a - target)/16)) (past - 16) := by
        rw [off]
        simp only [Nat.min_def]
        split <;> split <;> split <;> omega
      obtain ⟨slots, endSlot⟩ := aligned
      have safe : target + 16 ≤ past - 16 := by omega
      have sourceOut : ¬ (target ≤ min (source + 16 * ((a-target)/16)) (past - 16)
          + (a-(target+16))%16 ∧ min (source + 16*((a-target)/16)) (past-16)
          + (a-(target+16))%16 < target + 16) := by
        simp only [Nat.min_def]
        split <;> omega
      simp only [if_pos later, if_pos all, sourceEq, if_neg sourceOut, byte]
    · have outside : ¬ (target ≤ a ∧ a < past) := by omega
      simp only [if_neg later, if_neg outside, if_neg first]

set_option maxRecDepth 5000 in
/-- The checked forward copy stays within its list loan and retains the linked image. -/
theorem compact_copy_in_loan (base cont : Val) (s : Cpu) (rows : Region) (source target : Nat)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 250) (live : s.ms = none)
    (apart : ∀ off ∈ ([250, 253, 256, 260, 264, 268, 272] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 236) = true)
    (valid : rows.Valid) (codeValid : (Region.mk base image.length).Valid)
    (disjoint : rows.Disjoint ⟨base, image.length⟩)
    (srcFits : source + 16 ≤ rows.base.toNat + rows.size)
    (dstBase : rows.base.toNat ≤ target) (dstFits : target + 16 ≤ rows.base.toNat + rows.size)
    (safe : target ≤ source)
    (src : s.regs.r9 = BitVec.ofNat 64 source) (dst : s.regs.r10 = BitVec.ofNat 64 target) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 7 ∧
      trace = compactMoveTrace base (BitVec.ofNat 64 source) (BitVec.ofNat 64 target) ∧
      t.rip = address base 236 ∧ t.ms = none ∧
      t.regs = {s.regs with
        r9 := BitVec.ofNat 64 (source + 16)
        r10 := BitVec.ofNat 64 (target + 16)
        r11 := t.regs.r11} ∧ HasImage base t.mem ∧
      memoryBytes t.mem = fun a =>
        if target ≤ a ∧ a < target + 16 then memoryBytes s.mem (source + (a - target))
        else memoryBytes s.mem a := by
  have limit : rows.base.toNat + rows.size ≤ 2^64 := valid
  let lo := s.mem.readSize .q s.regs.r9
  let hi := s.mem.readSize .q (s.regs.r9 + 8)
  let m1 := s.mem.writeSize .q s.regs.r10 lo
  let m2 := m1.writeSize .q (s.regs.r10 + 8) hi
  have src8 : s.regs.r9 + 8 = BitVec.ofNat 64 (source + 8) := by rw [src, BitVec.ofNat_add]; rfl
  have dst8 : s.regs.r10 + 8 = BitVec.ofNat 64 (target + 8) := by rw [dst, BitVec.ofNat_add]; rfl
  have loaded1 : HasImage base m1 := by
    unfold m1
    rw [dst]
    exact image_writeWord_of_loans loaded rows codeValid disjoint _ dstBase (by omega) (by omega) lo
  have loaded2 : HasImage base m2 := by
    unfold m2
    rw [dst8]
    exact image_writeWord_of_loans loaded1 rows codeValid disjoint _ (by omega) (by omega) (by omega) hi
  have readHi : m1.readSize .q (s.regs.r9 + 8) = hi := by
    unfold m1 hi
    rw [src8, dst]
    exact readWord_after_disjoint_write _ _ _ _ (by omega) (by omega) (Or.inr (by omega))
  obtain ⟨t, trace, run, len, shape, tPc, tLive, tMem, tRegs⟩ :=
    compact_move base cont s loaded pc live apart canon loaded1 loaded2 readHi
  refine ⟨t, trace, run, len, by rwa [src, dst] at shape, tPc, tLive, ?_, tMem.symm ▸ loaded2, ?_⟩
  · rw [tRegs, src, dst, BitVec.ofNat_add, BitVec.ofNat_add]
    rfl
  · rw [tMem, dst8, src8, dst, src]
    exact copySlot_bytes s.mem source target (by omega) (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
/-- The complete forward loop copies the surviving suffix and fills the vacated tail. -/
theorem compact_loop (base cont : Val) (rows : Region) (n target source : Nat) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 236) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (valid : rows.Valid) (codeValid : (Region.mk base image.length).Valid)
    (disjoint : rows.Disjoint ⟨base, image.length⟩)
    (fits : 8 + 16 * (target + n) ≤ rows.size)
    (srcBound : source ≤ target + n) (order : n = 0 ∨ target < source)
    (endPtr : s.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat (target+n)))
    (srcPtr : s.regs.r9 = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat source))
    (dstPtr : s.regs.r10 = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat target)) :
    let slot (i : Nat) := RangesRemove.slotAddress rows.base.toNat i
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 2 + 12*n ∧ trace = compactLoopTrace base rows.base n target source ∧
      t.rip = address base 274 ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r) ∧
      HasImage base t.mem ∧
      memoryBytes t.mem = compactBytes (memoryBytes s.mem) (slot target) (slot source) (slot (target+n)) := by
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address base off) = true :=
    fun off member => canon off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  let slot (i : Nat) := RangesRemove.slotAddress rows.base.toNat i
  have slotNext (i : Nat) : slot (i+1) = slot i + 16 := by simp [slot, RangesRemove.slotAddress]; omega
  induction n generalizing s target source with
  | zero =>
    have done : s.regs.r10 = s.regs.r8 := by rw [dstPtr, endPtr, Nat.add_zero]
    have step236 := at_step loaded pc live (pc ▸ apart 236 (by decide))
      (by decide +kernel) (by decide +kernel : decode (image.drop 236) =
        some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩)
    let u := {s with flags := Flags.sub .q s.regs.r10 s.regs.r8 s.flags, rip := address base 239}
    rw [cmp_regs s live .r10 .r8 3, pc, address_next base 236 3] at step236
    change transition base cont s _ u at step236
    have step239 := at_step (off := 239) (s := u) loaded rfl live (apart 239 (by decide))
      (by decide +kernel) (by decide +kernel : decode (image.drop 239) = some ⟨.jcc .e 33, 2⟩)
    have yes : Cc.eval .e u.flags = true := by simp [u, Cc.eval, zf_sub, done]
    have dst : u.rip + BitVec.ofNat 64 2 + 33 = address base 274 := by
      change address base 239 + BitVec.ofNat 64 2 + 33 = _
      rw [address_next base 239 2]
      exact address_next base 241 33
    rw [branch_taken u live .e 33 2 _ yes dst (canon 274 (by decide +kernel))] at step239
    refine ⟨_, _, .next step236 (.next step239 (.nil _)), by change 2 ≤ 2; decide, ?_, rfl, live,
      fun _ _ _ _ => rfl, loaded, ?_⟩
    · simp [compactLoopTrace, compactTestTrace, siteObservation, observe, operandAddress, u, pc]
    · funext a
      change memoryBytes s.mem a = compactBytes (memoryBytes s.mem) (slot target) (slot source) (slot (target+0)) a
      unfold compactBytes
      rw [Nat.add_zero, if_neg (by omega)]
  | succ n ih =>
    let past := target + (n+1)
    let cursor := min source (past-1)
    let addr (i : Nat) := BitVec.ofNat 64 (slot i)
    have limit : rows.base.toNat + rows.size ≤ 2^64 := valid
    have addrDiff (i j : Nat) (hi : i ≤ past) (hj : j ≤ past) (different : i ≠ j) :
        addr i ≠ addr j := by
      intro eq
      have iBound : slot i ≤ 2^64 := by
        change 8 + 16 * past ≤ rows.size at fits
        simp only [slot, RangesRemove.slotAddress]
        omega
      have jBound : slot j ≤ 2^64 := by
        change 8 + 16 * past ≤ rows.size at fits
        simp only [slot, RangesRemove.slotAddress]
        omega
      have natEq := congrArg BitVec.toNat eq
      change slot i % 2^64 = slot j % 2^64 at natEq
      simp only [slot, RangesRemove.slotAddress] at natEq iBound jBound
      by_cases ib : rows.base.toNat + 8 + 16 * i = 2^64
      · have jb : rows.base.toNat + 8 + 16 * j < 2^64 := by omega
        rw [ib, Nat.mod_self, Nat.mod_eq_of_lt jb] at natEq
        omega
      · by_cases jb : rows.base.toNat + 8 + 16*j = 2^64
        · rw [jb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at natEq
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at natEq
          omega
    have pending : s.regs.r10 ≠ s.regs.r8 := by
      rw [dstPtr, endPtr]
      exact addrDiff target past (by dsimp [past]; omega) (by omega) (by dsimp [past]; omega)
    obtain ⟨u, selected, select, selLen, selShape, uLive, uMem, decision⟩ :=
      compact_loop_dispatch base cont s loaded pc live (bound _ (by decide +kernel))
        (branches _ (by decide +kernel))
    rw [if_neg pending] at decision
    obtain ⟨uPc, uRegs⟩ := decision
    have chosen : u.regs.r9 = addr cursor := by
      rw [uRegs, srcPtr, endPtr]
      change (if addr source = addr past then addr source - 16 else addr source) = _
      by_cases atEnd : source = past
      · rw [atEnd, if_pos rfl, show cursor = past-1 from Nat.min_eq_right (by omega)]
        have prior : addr past = addr (past-1) + 16 := by
          rw [show past = (past-1)+1 by dsimp [past]; omega] at ⊢
          have eq : slot past = slot (past-1) + 16 := by
            simp only [slot, RangesRemove.slotAddress, past]
            omega
          change BitVec.ofNat 64 (slot past) = BitVec.ofNat 64 (slot (past-1)) + 16
          rw [eq, BitVec.ofNat_add]
          rfl
        rw [prior]
        change addr (past-1) + 16#64 - 16#64 = addr (past-1)
        rw [BitVec.add_sub_cancel]
      · have h := addrDiff source past srcBound (by omega) atEnd
        rw [if_neg h, show cursor = source from Nat.min_eq_left (by omega)]
    have dst : u.regs.r10 = addr target := by rw [uRegs]; exact dstPtr
    have cursorUpper : cursor ≤ past-1 := Nat.min_le_right _ _
    have generalBound : 8 + 16 * past ≤ rows.size := fits
    have srcFits : slot cursor + 16 ≤ rows.base.toNat + rows.size := by
      simp only [slot, RangesRemove.slotAddress]
      omega
    have dstFits : slot target + 16 ≤ rows.base.toNat + rows.size := by
      simp only [slot, RangesRemove.slotAddress, past] at generalBound ⊢
      omega
    have sourceAbove : target < source := order.resolve_left (by omega)
    have safe : slot target ≤ slot cursor := by
      have low : target ≤ cursor := Nat.le_min.mpr ⟨by omega, by dsimp [past]; omega⟩
      simp only [slot, RangesRemove.slotAddress]
      omega
    obtain ⟨v, moved, copy, moveLen, copyShape, vPc, vLive, vRegs, vImage, vBytes⟩ :=
      compact_copy_in_loan base cont u rows (slot cursor) (slot target) (uMem.symm ▸ loaded)
        uPc uLive (bound _ (by decide +kernel)) (canon 236 (by decide +kernel))
        valid codeValid disjoint srcFits (by simp only [slot, RangesRemove.slotAddress]; omega) dstFits safe chosen dst
    have endEq : target+1+n = past := by dsimp [past]; omega
    have nextEnd : v.regs.r8 = addr (target+1+n) := by
      rw [vRegs, uRegs, endEq]
      exact endPtr
    have nextSource : v.regs.r9 = addr (cursor+1) := by rw [vRegs]; simp only [addr, slotNext]
    have nextDest : v.regs.r10 = addr (target+1) := by rw [vRegs]; simp only [addr, slotNext]
    have nextOrder : n = 0 ∨ target+1 < cursor+1 := by
      by_cases last : n = 0
      · exact Or.inl last
      · right
        have h : target < cursor := Nat.lt_min.mpr ⟨sourceAbove, by dsimp [past]; omega⟩
        omega
    obtain ⟨t, rest, finish, restLen, restShape, exit, tLive, tRegs, tImage, tBytes⟩ :=
      ih (target+1) (cursor+1) v vImage vPc vLive (by rwa [endEq]) (by omega)
        nextOrder nextEnd nextSource nextDest
    refine ⟨t, _, chain_join (chain_join select copy) finish, ?_, ?_, exit, tLive, ?_, tImage, ?_⟩
    · simp only [List.length_append, moveLen]
      omega
    · have pinned : decide (s.regs.r9 = s.regs.r8) = decide (source = past) := by
        rw [srcPtr, endPtr]
        change decide (addr source = addr past) = _
        by_cases h : source = past
        · simp [h]
        · have ne := addrDiff source past srcBound (by omega) h
          simp [h, ne]
      rw [selShape, copyShape, restShape, decide_eq_false pending, pinned, compactLoopTrace]
      rw [show target+n+1 = past by dsimp [past]; omega]
    · intro r h9 h10 h11
      rw [tRegs r h9 h10 h11, vRegs, uRegs]
      cases r <;> first | exact (h9 rfl).elim | exact (h10 rfl).elim | exact (h11 rfl).elim | rfl
    · have srcEq : slot cursor = min (slot source) (slot past - 16) := by
        simp only [slot, cursor, RangesRemove.slotAddress, Nat.min_def]
        split <;> split <;> omega
      rw [uMem, srcEq] at vBytes
      have composed := compact_copy_compose (memoryBytes s.mem) (memoryBytes v.mem) (slot target)
        (slot source) (slot past) (by simp only [slot, RangesRemove.slotAddress, past]; omega)
        (by simp only [slot, RangesRemove.slotAddress]; omega)
        ⟨n+1, by simp only [slot, RangesRemove.slotAddress, past]; omega⟩ vBytes
      change memoryBytes t.mem = compactBytes (memoryBytes s.mem) (slot target) (slot source) (slot past)
      rw [← composed, ← slotNext target, ← srcEq, ← slotNext cursor, ← endEq]
      exact tBytes

/-- The overlap and loss paths share destination setup before compaction. -/
theorem compact_entry (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 227) (live : s.ms = none)
    (apart : ∀ off ∈ ([227, 231, 234] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 274) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 3 ∧ trace = compactEntryTrace base ∧
      t.rip = address base (if s.regs.rcx + 16 = s.regs.r9 then 274 else 236) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = {s.regs with r10 := s.regs.rcx + 16} := by
  let p231 := {s with regs := {s.regs with r10 := s.regs.rcx + 16}, rip := address base 231}
  let p234 := {p231 with
    flags := Flags.sub .q p231.regs.r10 s.regs.r9 s.flags
    rip := address base 234}
  have step227 := at_step loaded pc live (pc ▸ apart 227 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 227) =
      some ⟨.lea .q .r10 {base := some .rcx, disp := 16}, 4⟩)
  rw [lea_offset s live .r10 .rcx 16 4, pc, address_next base 227 4] at step227
  change transition base cont s _ p231 at step227
  have step231 := at_step (off := 231) (s := p231) loaded rfl live (apart 231 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 231) =
      some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩)
  rw [cmp_regs p231 live .r10 .r9 3, show p231.rip = address base 231 from rfl,
    address_next base 231 3] at step231
  change transition base cont p231 _ p234 at step231
  have step234 := at_step (off := 234) (s := p234) loaded rfl live (apart 234 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 234) = some ⟨.jcc .e 38, 2⟩)
  by_cases same : s.regs.rcx + 16 = s.regs.r9
  · have yes : Cc.eval .e p234.flags = true := by simp [p234, p231, Cc.eval, zf_sub, show s.regs.rcx + 16#64 = s.regs.r9 from same]
    have dst : p234.rip + BitVec.ofNat 64 2 + 38 = address base 274 := by
      change address base 234 + BitVec.ofNat 64 2 + 38 = _
      rw [address_next base 234 2]
      exact address_next base 236 38
    rw [branch_taken p234 live .e 38 2 _ yes dst canon] at step234
    refine ⟨_, _, .next step227 (.next step231 (.next step234 (.nil _))), rfl,
      ?_, by rw [if_pos same], live, rfl, rfl⟩
    simp [compactEntryTrace, siteObservation, observe, operandAddress, pc, p231, p234]
  · have no : Cc.eval .e p234.flags = false := by simp [p234, p231, Cc.eval, zf_sub, show s.regs.rcx + 16#64 ≠ s.regs.r9 from same]
    rw [branch_skipped p234 live .e 38 2 _ no (address_next base 234 2)] at step234
    refine ⟨_, _, .next step227 (.next step231 (.next step234 (.nil _))), rfl,
      ?_, by rw [if_neg same], live, rfl, rfl⟩
    simp [compactEntryTrace, siteObservation, observe, operandAddress, pc, p231, p234]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The fetched compaction entry either skips an unchanged suffix or compacts it in full. -/
theorem compact_from_merge (base cont : Val) (rows : Region) (first past count : Nat) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 227) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (valid : rows.Valid) (codeValid : (Region.mk base image.length).Valid)
    (disjoint : rows.Disjoint ⟨base, image.length⟩)
    (fits : 8 + 16 * count ≤ rows.size) (countBound : count ≤ 6)
    (order : first < past ∧ past ≤ count)
    (endPtr : s.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat count))
    (srcPtr : s.regs.r9 = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat past))
    (firstPtr : s.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress rows.base.toNat first)) :
    let slot (i : Nat) := RangesRemove.slotAddress rows.base.toNat i
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 5 + 12 * (count - (first+1)) ∧
      trace = compactSetupTrace base rows.base first past count ∧
      t.rip = address base 274 ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r) ∧
      HasImage base t.mem ∧
      memoryBytes t.mem = compactBytes (memoryBytes s.mem) (slot (first+1)) (slot past) (slot count) := by
  let slot (i : Nat) := RangesRemove.slotAddress rows.base.toNat i
  have stepAddress : s.regs.rcx + 16 = BitVec.ofNat 64 (slot (first+1)) := by
    rw [firstPtr, show RangesRemove.slotAddress rows.base.toNat first = slot first from rfl]
    have eq : slot (first+1) = slot first + 16 := by simp [slot, RangesRemove.slotAddress]; omega
    rw [eq, BitVec.ofNat_add]
    rfl
  have same : s.regs.rcx + 16 = s.regs.r9 ↔ first + 1 = past := by
    rw [stepAddress, srcPtr]
    change (BitVec.ofNat 64 (slot (first+1)) = BitVec.ofNat 64 (slot past)) ↔ first+1 = past
    constructor
    · intro equal
      simp only [slot, RangesRemove.slotAddress, BitVec.ofNat_add] at equal
      have eq : BitVec.ofNat 64 (16 * (first+1)) = BitVec.ofNat 64 (16*past) := by bv_omega
      have n := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at n
      omega
    · intro same
      rw [same]
  have all : ∀ off ∈ ([227, 231, 234] : List Nat), address base off ≠ cont := by
    intro off h
    apply apart
    simp at h
    omega
  obtain ⟨u, prepared, prep, prepLen, prepShape, uPc, uLive, uMem, uRegs⟩ :=
    compact_entry base cont s loaded pc live all (canon 274 (by decide +kernel))
  by_cases equal : first + 1 = past
  · rw [if_pos (same.mpr equal)] at uPc
    refine ⟨u, prepared, prep, by omega, ?_, uPc, uLive, ?_, uMem.symm ▸ loaded, ?_⟩
    · rw [prepShape, compactSetupTrace, if_pos equal, List.append_nil]
    · intro r _ h10 _
      rw [uRegs]
      cases r <;> first | exact (h10 rfl).elim | rfl
    · rw [uMem, ← equal]
      change memoryBytes s.mem = compactBytes (memoryBytes s.mem) (slot (first+1))
        (slot (first+1)) (slot count)
      have slots : slot count = slot (first+1) + 16 * (count-(first+1)) := by
        simp only [slot, RangesRemove.slotAddress]
        omega
      rw [slots, compact_same_cursor]
  · rw [if_neg (fun h => equal (same.mp h))] at uPc
    have endEq : first + 1 + (count - (first+1)) = count := by omega
    have nFits : 8 + 16 * (first + 1 + (count - (first+1))) ≤ rows.size := by rwa [endEq]
    have uEnd : u.regs.r8 = BitVec.ofNat 64 (slot (first + 1 + (count-(first+1)))) := by
      rw [uRegs, endEq]
      exact endPtr
    have uSrc : u.regs.r9 = BitVec.ofNat 64 (slot past) := by rw [uRegs]; exact srcPtr
    have uDst : u.regs.r10 = BitVec.ofNat 64 (slot (first+1)) := by rw [uRegs]; exact stepAddress
    obtain ⟨t, done, run, len, doneShape, tPc, tLive, tRegs, tImage, bytes⟩ :=
      compact_loop base cont rows (count - (first+1)) (first+1) past u (uMem.symm ▸ loaded)
        uPc uLive apart canon valid codeValid disjoint nFits (by rw [endEq]; omega)
        (Or.inr (by omega)) uEnd uSrc uDst
    refine ⟨t, prepared ++ done, chain_join prep run, ?_, ?_, tPc, tLive, ?_, tImage, ?_⟩
    · rw [List.length_append]
      omega
    · rw [prepShape, doneShape, compactSetupTrace, if_neg equal]
    · intro r h9 h10 h11
      rw [tRegs r h9 h10 h11, uRegs]
      cases r <;> first | exact (h10 rfl).elim | rfl
    · rw [endEq, uMem] at bytes
      exact bytes

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
/-- Compaction and the final stores realize the selected merge with stable trailing bytes. -/
theorem compact_finalize (os : OS) (load : Load os.profile) (entry s : Cpu) (first past count : Nat)
    (loans : Loans os.profile image (memoryBytes entry.mem) (layout load entry))
    (loaded : HasImage load.actualEntry s.mem)
    (pc : s.rip = address load.actualEntry 227) (live : s.ms = none)
    (canon : ∀ off ∈ offsets, canonical (address load.actualEntry off) = true)
    (targetCanonical : canonical (layout load entry).continuation = true)
    (saved : s.mem.readSize .q s.regs.rsp = (layout load entry).continuation)
    (stack : s.regs.rsp = entry.regs.rsp) (list : s.regs.rdi = entry.regs.rdi)
    (small : count ≤ 6) (order : first < past ∧ past ≤ count)
    (firstPtr : s.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat first))
    (srcPtr : s.regs.r9 = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat past))
    (endPtr : s.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat count))
    (fits : 8 + 16 * count ≤ (listLoan (memoryBytes entry.mem) (layout load entry)).size) :
    let start := RangesRemove.slotAddress entry.regs.rdi.toNat first
    let dst := RangesRemove.slotAddress entry.regs.rdi.toNat (first+1)
    let src := RangesRemove.slotAddress entry.regs.rdi.toNat past
    let edge := RangesRemove.slotAddress entry.regs.rdi.toNat count
    ∃ t trace, Chain (transition load.actualEntry (layout load entry).continuation) s trace t ∧
      trace.length ≤ 10 + 12 * (count - (first+1)) ∧
      trace = compactFinalTrace load.actualEntry entry.regs.rdi entry.regs.rsp first past count ∧ t.rip = (layout load entry).continuation ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) ∧
      memoryBytes t.mem = fun a => if a = entry.regs.rdi.toNat then UInt8.ofBitVec (s.regs.rax.setWidth 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 s.regs.rsi.toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 s.regs.rdx.toNat).getD (a-start-8) 0
        else compactBytes (memoryBytes s.mem) dst src edge a := by
  let l := layout load entry
  let rows := listLoan (memoryBytes entry.mem) l
  let start := RangesRemove.slotAddress entry.regs.rdi.toNat first
  let dst := RangesRemove.slotAddress entry.regs.rdi.toNat (first+1)
  let src := RangesRemove.slotAddress entry.regs.rdi.toNat past
  let edge := RangesRemove.slotAddress entry.regs.rdi.toNat count
  obtain ⟨v, moved, moves, moveLen, moveShape, vPc, vLive, vRegs, vImage, vBytes⟩ :=
    compact_from_merge l.code l.continuation rows first past count s loaded pc live
      (offset_apart os load entry loans) canon loans.list loans.code loans.listCode fits small order
      endPtr srcPtr firstPtr
  have vStack : v.regs.rsp = s.regs.rsp := vRegs .rsp (by decide) (by decide) (by decide)
  have haveReturn : v.mem.readSize .q v.regs.rsp = l.continuation := by
    rw [vStack, ← saved]
    apply readSize_of_bytes
    intro i hi
    have stkLen : os.profile.stack = 8 := by cases os <;> rfl
    let a := s.regs.rsp + BitVec.ofNat 64 i
    change memoryBytes v.mem a.toNat = memoryBytes s.mem a.toNat
    rw [vBytes]
    unfold compactBytes
    rw [if_neg]
    intro copied
    apply loans.listStack a
    · change entry.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < entry.regs.rdi.toNat + rows.size
      change 8 + 16 * count ≤ rows.size at fits
      simp only [RangesRemove.slotAddress] at copied
      have rowBase : rows.base = entry.regs.rdi := rfl
      rw [rowBase] at copied
      omega
    · have extent : entry.regs.rsp.toNat + os.profile.stack ≤ 2^64 := loans.stack
      have offFits : i < os.profile.stack := by rw [stkLen]; exact hi
      have loc : a.toNat = entry.regs.rsp.toNat + i := by
        dsimp [a]
        rw [stack]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : entry.regs.rsp.toNat + i < 2^64)]
      change entry.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < entry.regs.rsp.toNat + os.profile.stack
      rw [loc]
      omega
  have stackW : v.regs.rsp = entry.regs.rsp := vStack.trans stack
  have listW : v.regs.rdi = entry.regs.rdi := (vRegs .rdi (by decide) (by decide) (by decide)).trans list
  have slotW : v.regs.rcx = BitVec.ofNat 64 start :=
    (vRegs .rcx (by decide) (by decide) (by decide)).trans firstPtr
  have fitsW : 8 + 16 * first + 16 ≤ rows.size := by
    change 8 + 16 * count ≤ rows.size at fits
    omega
  obtain ⟨t, finalTrace, final, finalLen, finalShape, tPc, tLive, tStack, tMem, status, tRegs⟩ :=
    finalize_in_loan os load entry v first loans vImage vPc vLive
      targetCanonical haveReturn stackW listW slotW fitsW
  refine ⟨t, _, chain_join moves final, ?_, ?_, tPc, tLive, by rwa [vStack] at tStack, status, ?_, ?_⟩
  · rw [List.length_append, finalLen]
    omega
  · rw [moveShape, finalShape]
    rfl
  · intro r keep
    rw [tRegs r keep]
    apply vRegs r <;> rcases keep with h | h | h | h | h | h <;> subst r <;> decide
  · have startFits : start + 16 ≤ 2^64 := by
      have limit : entry.regs.rdi.toNat + rows.size ≤ 2 ^ 64 := loans.list
      simp only [start, RangesRemove.slotAddress]
      omega
    have loValue : v.regs.rsi = s.regs.rsi := vRegs .rsi (by decide) (by decide) (by decide)
    have hiValue : v.regs.rdx = s.regs.rdx := vRegs .rdx (by decide) (by decide) (by decide)
    have countW : v.regs.rax = s.regs.rax := vRegs .rax (by decide) (by decide) (by decide)
    have headerBytes (m : Mem) (a : Val) :
        memoryBytes (m.writeSize .b entry.regs.rdi a) =
          fun q => if q = entry.regs.rdi.toNat then UInt8.ofBitVec (a.setWidth 8) else memoryBytes m q := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
        writeByte_machine m entry.regs.rdi.toNat a entry.regs.rdi.isLt
    rw [tMem, loValue, hiValue, countW, listW, headerBytes,
      writeWord_machine _ _ _ (by omega : start + 8 + 8 ≤ 2^64),
      writeWord_machine _ _ _ (by omega : start + 8 ≤ 2^64), vBytes]
    funext a
    let lo := EthLib.Base.ByteOrder.toLE 8 s.regs.rsi.toNat
    let hi := EthLib.Base.ByteOrder.toLE 8 s.regs.rdx.toNat
    let after := compactBytes (memoryBytes s.mem) dst src edge a
    change (if a = entry.regs.rdi.toNat then UInt8.ofBitVec (s.regs.rax.setWidth 8)
        else if start + 8 ≤ a ∧ a < start + 8 + 8 then hi.getD (a - (start + 8)) 0
        else if start ≤ a ∧ a < start + 8 then lo.getD (a - start) 0 else after) =
      (if a = entry.regs.rdi.toNat then UInt8.ofBitVec (s.regs.rax.setWidth 8)
        else if start ≤ a ∧ a < start + 8 then lo.getD (a - start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then hi.getD (a - start - 8) 0 else after)
    by_cases header : a = entry.regs.rdi.toNat
    · simp only [if_pos header]
    · rw [if_neg header, if_neg header]
      by_cases lower : start ≤ a ∧ a < start + 8
      · have notUpper : ¬ (start + 8 ≤ a ∧ a < start + 8 + 8) := by omega
        simp only [if_pos lower, if_neg notUpper]
      · by_cases upper : start + 8 ≤ a ∧ a < start + 16
        · simp only [if_neg lower, if_pos upper, Nat.sub_add_eq]
        · simp only [if_neg lower, if_neg upper]

end Quic.RangesAdd.X86_64
