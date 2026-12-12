import Proofs.QuicAssignIDsX86Branch
import Proofs.QuicAssignIDsX86Memory

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (move flagsAt pcAt branch allOnes compareZero memCmp)

set_option maxRecDepth 12000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

def selectedAddress (b : Layout) : Option Nat → Address
  | none => 0
  | some slot => b.stream slot

def rowTrace (base : Address) (b : Layout) (row : Flag) : List Access :=
  [idle base 8 4, idle base 9 2, idle base 10 7, idle base 11 3,
    readAt base 12 5 (b.idWord row.1), idle base 13 2] ++
    (if row.2 then [idle base 14 3] else []) ++
    [readAt base 15 4 (address (b.stream row.1) nextOffset), idle base 16 2]

def scanTrace (base : Address) (b : Layout) (links : List Flag) : List Access :=
  links.flatMap (rowTrace base b) ++ [idle base 8 4, idle base 9 2]

structure ScanFrame (s t : Cpu) : Prop where
  registers : ∀ r : GPR, r ≠ .rdx → r ≠ .r8 → r ≠ .r10 → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  direction : t.flags.df = s.flags.df
  oracle : t.oracle.bits = s.oracle.bits
  ambient : {t with regs := s.regs, mem := s.mem, flags := s.flags, rip := s.rip, oracle := s.oracle} = s

theorem ScanFrame.trans {s t u : Cpu} (a : ScanFrame s t) (b : ScanFrame t u) :
    ScanFrame s u := by
  refine ⟨fun q h₁ h₂ h₃ => (b.registers q h₁ h₂ h₃).trans (a.registers q h₁ h₂ h₃),
    b.memory.trans a.memory, b.direction.trans a.direction, b.oracle.trans a.oracle, ?_⟩
  exact (congrArg (fun m : Cpu =>
    {m with regs := s.regs, mem := s.mem, flags := s.flags, rip := s.rip, oracle := s.oracle})
    b.ambient).trans a.ambient

theorem ScanFrame.ready {base stop : Address} {s t : Cpu} (h : Ready base stop s)
    (f : ScanFrame s t) : Ready base stop t := by
  refine ⟨f.memory.symm ▸ h.loaded, ?_, h.apart⟩
  have same := congrArg (fun m : Cpu => m.ms) f.ambient
  exact same.trans h.live

theorem siteJump (base : Address) (i j len : Nat) (disp : Int)
    (rel : BitVec.ofNat 64 (offsets[i]?.getD 0) + BitVec.ofNat 64 len + (↑disp : Address) =
      BitVec.ofNat 64 (offsets[j]?.getD 0)) :
    site base i + BitVec.ofNat 64 len + (↑disp : Address) = site base j := by
  unfold site address
  rw [BitVec.add_assoc base, BitVec.add_assoc base, rel]

theorem cmpImm (s : Cpu) (r : GPR) (imm : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.imm imm), n⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get r) (↑imm : Word) s.flags) (address s.rip n) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, address]

theorem testLink {base stop : Address} {s : Cpu}
    (ready : Ready base stop s) (pc : s.rip = site base 8)
    (dest : canonical (site base 17) = true) :
    ∃ t, Walk base stop [idle base 8 4, idle base 9 2] s t ∧
      Ready base stop t ∧ t.rip = site base (if s.regs.rdx = noID then 17 else 10) ∧
      t.regs = s.regs ∧ ScanFrame s t := by
  let a := flagsAt s (Flags.sub .q s.regs.rdx noID s.flags) (site base 9)
  let t := pcAt a (site base (if s.regs.rdx = noID then 17 else 10))
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have first : Walk base stop [idle base 8 4] s a := by
    apply atStep (i := ⟨8, by decide⟩) ready pc
    · change (⟨s.rip,4,none,none⟩ : Access) = _
      rw [pc]
      rfl
    · change step ⟨.bin .cmp .q (.reg .rdx) (.imm ↑(-1 : Int)),4⟩ s = _
      rw [cmpImm s .rdx (-1) 4 ready.live, pc]
      change flagsAt s (Flags.sub .q s.regs.rdx noID s.flags) (address (address base 39) 4) = _
      rw [address_add]
      rfl
  have second : Walk base stop [idle base 9 2] a t := by
    apply atStep (i := ⟨9, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.jcc .e ↑(26 : Int),2⟩ a = _
      have target : a.rip + 2#64 + (↑(26 : Int) : Word) = site base 17 :=
        siteJump base 9 17 2 26 (by decide)
      rw [branch a .e 26 2 readyA.live (target ▸ dest)]
      have flag : Cc.eval .e a.flags = (s.regs.rdx == noID) := compareZero ..
      rw [flag]
      by_cases sentinel : s.regs.rdx = noID
      · simp only [sentinel, beq_self_eq_true, if_true, target, t]
      · simp only [beq_eq_false_iff_ne.mpr sentinel, sentinel, Bool.false_eq_true, if_false,
          BitVec.add_zero, t]
        congr 1
        change address (address base 43) 2 + 0#64 = address base 45
        rw [BitVec.add_zero, address_add]
  refine ⟨t, first.append second, ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl,
    fun _ _ _ _ => rfl, rfl, ?_, rfl, rfl⟩
  rfl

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

private theorem signedWord (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

theorem strideLow (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signedWord, signedWord]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem strideAddress {base stop : Address} {s : Cpu} {b : Layout} {slot : Nat}
    (ready : Ready base stop s) (pc : s.rip = site base 10)
    (cursor : s.regs.rdx = BitVec.ofNat 64 slot)
    (table : s.regs.rdi = address b.state b.streamOffset) :
    ∃ t, Walk base stop [idle base 10 7, idle base 11 3] s t ∧ Ready base stop t ∧
      t.rip = site base 12 ∧ t.regs.r10 = b.stream slot ∧ t.regs.r8 = s.regs.r8 ∧ ScanFrame s t := by
  let a := step ⟨.imulr .q .r10 (.reg .rdx) (some 352),7⟩ s
  let t := step ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩ a
  have factsA : a.regs = {s.regs with r10 := s.regs.rdx * 352} ∧ a.rip = site base 11 ∧
      ScanFrame s a := by
    simp [a, step, Cpu.stopped, ready.live, Op.lockIllegal, imulrEncodable, Cpu.readOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, allOnes, pc, site, offsets, address, strideLow, ScanFrame,
      Flags.mulFlags, show (Size.q != Size.b) = true by decide]
    constructor
    · exact address_add base 45 7
    · refine ⟨?_, rfl, rfl, rfl, ?_⟩
      · intro q _ _ nr
        cases q <;> simp_all [Regs.get]
      · cases s
        simp_all
        exact ready.live.symm
  obtain ⟨regsA, pcA, frameA⟩ := factsA
  have readyA := frameA.ready ready
  have first : Walk base stop [idle base 10 7] s a := by
    apply atStep (i := ⟨10, by decide⟩) ready pc
    · change (⟨s.rip,7,none,none⟩ : Access) = _
      rw [pc]
      rfl
    · rfl
  have second : Walk base stop [idle base 11 3] a t := by
    apply atStep (i := ⟨11, by decide⟩) readyA pcA
    · change (⟨a.rip,3,none,none⟩ : Access) = _
      rw [pcA]
      rfl
    · rfl
  have factsT : t.regs.r10 = b.stream slot ∧ t.regs.r8 = s.regs.r8 ∧ t.rip = site base 12 ∧ ScanFrame a t := by
    unfold t
    rw [Quic.StreamCredit.X86_64.add a .r10 .rdi 3 readyA.live]
    have ea : s.regs.rdx * 352 + s.regs.rdi = b.stream slot := by
      rw [cursor, table, BitVec.add_comm, slotAddress]
    have next : a.rip + 3#64 = site base 12 := by rw [pcA]; exact address_add base 52 3
    simp [move, flagsAt, regsA, Regs.get, Regs.set, ea, next, ScanFrame, Flags.add,
      Flags.fromResult]
    refine ⟨ea, ?_, rfl, rfl, rfl, rfl⟩
    intro q _ _ nr
    cases q <;> simp_all [Regs.get]
  obtain ⟨selected, keep, pcT, frameT⟩ := factsT
  exact ⟨t, first.append second, frameT.ready readyA, pcT, selected, keep, frameA.trans frameT⟩


theorem selectRow {base stop : Address} {s : Cpu} {b : Layout} (row : Flag)
    (ready : Ready base stop s) (pc : s.rip = site base 12)
    (pointer : s.regs.r10 = b.stream row.1)
    (dest : canonical (site base 15) = true)
    (pending : s.mem.readSize .q (b.idWord row.1) = noID ↔ row.2 = true) :
    ∃ t, Walk base stop ([readAt base 12 5 (b.idWord row.1), idle base 13 2] ++
        (if row.2 then [idle base 14 3] else [])) s t ∧
      Ready base stop t ∧ t.rip = site base 15 ∧ t.regs.r10 = s.regs.r10 ∧
      t.regs.r8 = (if row.2 then b.stream row.1 else s.regs.r8) ∧ ScanFrame s t := by
  let v := s.mem.readSize .q (b.idWord row.1)
  let a := flagsAt s (Flags.sub .q v noID s.flags) (site base 13)
  let q := pcAt a (site base (if row.2 then 14 else 15))
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have readyQ : Ready base stop q := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₁₂ : Walk base stop [readAt base 12 5 (b.idWord row.1)] s a := by
    apply atStep (i := ⟨12, by decide⟩) ready pc
    · change observe ⟨.bin .cmp .q (.mem {base := some .r10, disp := ↑(32 : Int)})
          (.imm ↑(-1 : Int)),5⟩ s = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, pointer, pc, readAt, address, Layout.idWord, idOffset]
      rfl
    · change step ⟨.bin .cmp .q (.mem {base := some .r10, disp := ↑(32 : Int)})
          (.imm ↑(-1 : Int)),5⟩ s = _
      rw [memCmp s .r10 32 (-1) 5 ready.live, pc]
      change flagsAt s (Flags.sub .q (s.mem.readSize .q (address s.regs.r10 idOffset))
        noID s.flags) (address (address base 55) 5) = _
      rw [pointer, address_add]
      rfl
  have p₁₃ : Walk base stop [idle base 13 2] a q := by
    apply atStep (i := ⟨13, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.jcc .ne ↑(3 : Int),2⟩ a = _
      have target : a.rip + 2#64 + (↑(3 : Int) : Word) = site base 15 :=
        siteJump base 13 15 2 3 (by decide)
      rw [branch a .ne 3 2 readyA.live (target ▸ dest)]
      have flag : Cc.eval .ne a.flags = !(v == noID) := by
        change (!(Flags.sub .q v noID s.flags).zf) = _
        rw [compareZero]
      rw [flag]
      cases hp : row.2
      · have hv : v ≠ noID := fun eq => Bool.noConfusion (hp.symm.trans (pending.mp eq))
        simp [q, hp, hv, target]
      · have hv : v = noID := pending.mpr hp
        simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_zero, q,
          hp, if_true]
        congr 1
        change address (address base 60) 2 + 0#64 = address base 62
        rw [BitVec.add_zero, address_add]
  have frameQ : ScanFrame s q := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  cases hp : row.2
  · exact ⟨q, by simpa [hp] using p₁₂.append p₁₃, readyQ, by simp [q, pcAt, hp], rfl,
      by simp [q, pcAt, a, flagsAt, hp], frameQ⟩
  · let t := move q .r8 (b.stream row.1) (site base 15)
    have pcQ : q.rip = site base 14 := by simp [q, pcAt, hp]
    have p₁₄ : Walk base stop [idle base 14 3] q t := by
      apply atStep (i := ⟨14, by decide⟩) readyQ pcQ
      · change (⟨q.rip,3,none,none⟩ : Access) = _
        rw [pcQ]
        rfl
      · change step ⟨.mov .q (.reg .r8) (.reg .r10),3⟩ q = _
        rw [Quic.StreamCredit.X86_64.mov q .r8 .r10 3 readyQ.live, pcQ]
        change move q .r8 s.regs.r10 (address (address base 62) 3) = _
        rw [pointer, address_add]
        rfl
    have frameT : ScanFrame q t := by
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      intro register _ notR8 _
      cases register <;> simp_all [t, move, Regs.set, Regs.get]
    exact ⟨t, by simpa [hp] using p₁₂.append (p₁₃.append p₁₄), frameT.ready readyQ,
      rfl, rfl, by simp [t, move, Regs.set, hp], frameQ.trans frameT⟩

theorem jumpEffect (s : Cpu) (disp : Int) (live : s.ms = none) (dst : Address)
    (pc : s.rip + 2#64 + (↑disp : Word) = dst) (dest : canonical dst = true) :
    step ⟨.jmp (.rel disp),2⟩ s = pcAt s dst := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, pcAt, pc, dest]

theorem followLink {base stop : Address} {s : Cpu} {b : Layout} (row : Flag) (next : Option Flag)
    (ready : Ready base stop s) (pc : s.rip = site base 15)
    (pointer : s.regs.r10 = b.stream row.1)
    (dest : canonical (site base 8) = true)
    (nextWord : s.mem.readSize .q (address (b.stream row.1) nextOffset) = linkWord next) :
    ∃ t, Walk base stop [readAt base 15 4 (address (b.stream row.1) nextOffset), idle base 16 2] s t ∧
      Ready base stop t ∧ t.rip = site base 8 ∧
      t.regs.rdx = linkWord next ∧ t.regs.r8 = s.regs.r8 ∧ ScanFrame s t := by
  let a := move s .rdx (linkWord next) (site base 16)
  let t := pcAt a (site base 8)
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₁₅ : Walk base stop [readAt base 15 4 (address (b.stream row.1) nextOffset)] s a := by
    apply atStep (i := ⟨15, by decide⟩) ready pc
    · change observe ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := ↑(24 : Int)}),4⟩ s = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, pc, pointer, readAt, address, nextOffset]
      rfl
    · change step ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := ↑(24 : Int)}),4⟩ s = _
      rw [Quic.StreamCredit.X86_64.load s .rdx .r10 24 4 ready.live, pc]
      change move s .rdx (s.mem.readSize .q (address s.regs.r10 nextOffset))
        (address (address base 65) 4) = _
      rw [pointer, nextWord, address_add]
      rfl
  have p₁₆ : Walk base stop [idle base 16 2] a t := by
    apply atStep (i := ⟨16, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.jmp (.rel ↑(-32 : Int)),2⟩ a = pcAt a (site base 8)
      have target : a.rip + 2#64 + (↑(-32 : Int) : Word) = site base 8 :=
        siteJump base 16 8 2 (-32) (by decide)
      exact jumpEffect a (-32) readyA.live (site base 8) target dest
  refine ⟨t, p₁₅.append p₁₆, ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl, rfl,
    ?_, rfl, rfl, rfl, rfl⟩
  intro reg notRdx _ _
  cases reg <;> simp_all [t, pcAt, a, move, Regs.set, Regs.get]

theorem scanList {base stop : Address} {s : Cpu} {b : Layout} {input : Input}
    (wf : WellFormed b input) (ready : Ready base stop s) (pc : s.rip = site base 8)
    (code : ∀ i : Fin offsets.length, canonical (atSite base i) = true)
    (table : s.regs.rdi = address b.state b.streamOffset)
    (links : List Flag) (old : Option Nat)
    (inTable : ∀ row ∈ links, row.1 < b.streamCount)
    (cursor : s.regs.rdx = linkWord links.head?)
    (selected : s.regs.r8 = selectedAddress b old)
    (image : FlagImage b s.mem links) :
    ∃ t, Walk base stop (scanTrace base b links) s t ∧ Ready base stop t ∧
      t.rip = site base 17 ∧ t.regs.r8 = selectedAddress b (scan old links) ∧ ScanFrame s t := by
  induction links generalizing s old with
  | nil =>
    obtain ⟨t, walk, rt, pt, regs, frame⟩ := testLink ready pc (code ⟨17, by decide⟩)
    have none : s.regs.rdx = noID := cursor
    rw [if_pos none] at pt
    exact ⟨t, walk, rt, pt, (congrArg Regs.r8 regs).trans selected, frame⟩
  | cons row rest ih =>
    obtain ⟨idPending, nextID, restImage⟩ := image
    have hr : row ∈ row :: rest := List.mem_cons_self
    have cur : s.regs.rdx = BitVec.ofNat 64 row.1 := cursor
    obtain ⟨a, wa, ra, pa, regs, fa⟩ := testLink ready pc (code ⟨17, by decide⟩)
    rw [cur, if_neg (linkNotNone wf (inTable row hr))] at pa
    obtain ⟨p, wp, rp, pp, ptr, chosen, fp⟩ := strideAddress ra pa
      ((congrArg Regs.rdx regs).trans cur) ((congrArg Regs.rdi regs).trans table)
    obtain ⟨q, wq, rq, pq, ptrQ, chosenQ, fq⟩ := selectRow row rp pp ptr
      (code ⟨15, by decide⟩) (by rw [fp.memory, fa.memory]; exact idPending)
    obtain ⟨z, wz, rz, pz, next, chosenZ, fz⟩ := followLink row rest.head? rq pq (ptrQ.trans ptr)
      (code ⟨8, by decide⟩) (by rw [fq.memory, fp.memory, fa.memory]; exact nextID)
    let new := (pendingSlot row).or old
    have chosenNew : z.regs.r8 = selectedAddress b new := by
      rw [chosenZ, chosenQ, chosen, congrArg Regs.r8 regs, selected]
      cases bit : row.2 <;> simp [new, pendingSlot, bit, Option.or, selectedAddress]
    have span := fa.trans (fp.trans (fq.trans fz))
    have tableZ : z.regs.rdi = address b.state b.streamOffset :=
      (span.registers .rdi (by decide) (by decide) (by decide)).trans table
    obtain ⟨t, wt, rt, pt, ct, ft⟩ := ih rz pz tableZ new
      (fun r hr => inTable r (List.mem_cons_of_mem row hr)) next chosenNew
      (span.memory.symm ▸ restImage)
    exact ⟨t, by simpa only [scanTrace, List.flatMap_cons, rowTrace, List.append_assoc] using
        wa.append (wp.append (wq.append (wz.append wt))), rt, pt, ct, span.trans ft⟩

end Quic.AssignIDs.X86_64
