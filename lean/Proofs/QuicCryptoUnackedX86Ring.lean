import Proofs.QuicCryptoUnackedX86Initial

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def flagsAt (s : Cpu) (f : Flags) (pc : Address) : Cpu := {s with flags := f, rip := pc}

def addAt (s : Cpu) (dst : GPR) (rhs pc : Val) : Cpu :=
  let lhs := s.regs.get dst
  set (flagsAt s (Flags.add .q lhs rhs s.flags) pc) dst (lhs + rhs) pc

def shifted (s : Cpu) (kind : ShiftKind) (dst : GPR) (count : Nat) (pc : Address) : Cpu :=
  let a := s.regs.get dst
  let (cf, o1) := s.oracle.draw
  let (ofl, o2) := o1.draw
  let (af, o3) := o2.draw
  let v := match kind with
    | .shl => a <<< count
    | .shr => a >>> count
    | .sar => Value.sar .q a count
  {s with
    regs := s.regs.set dst v
    flags := Flags.shiftFlags kind .q a v count cf ofl af s.flags
    oracle := o3
    rip := pc}

theorem addEffect (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), n⟩ s =
      addAt s dst (s.regs.get src) (address s.rip n) := by
  simp [set, addAt, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, allOnes, Flags.addResult, address]

theorem shiftEffect (s : Cpu) (kind : ShiftKind) (dst : GPR) (count : BitVec 8) (n : Nat)
    (live : s.ms = none) (nonzero : Flags.shiftCount .q count ≠ 0) :
    step ⟨.shift kind .q (.reg dst) (.imm8 count), n⟩ s =
      shifted s kind dst (Flags.shiftCount .q count) (address s.rip n) := by
  cases kind <;>
    simp [shifted, set, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, nonzero,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, allOnes, address, Cpu.undefBit]

theorem stepLoad {base stop : Address} {s : Cpu} {i : Nat} (hi : i < offsets.length)
    (dst src : GPR) (disp : Val) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 =
      ⟨.mov .q (.reg dst) (.mem {base := some src, disp := disp}), n⟩)
    (ready : Ready base stop s) (here : s.rip = site base i)
    (next : address (site base i) n = site base (i+1)) :
    Walk base stop [readAt base i n (s.regs.get src + disp)] s
      (set s dst (s.mem.readSize .q (s.regs.get src + disp)) (site base (i+1))) := by
  have here' : s.rip = atSite base ⟨i, hi⟩ := by
    rw [here]
    simp [site, atSite, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  apply atStep ready here'
  · rw [ins]
    simp [observe, Ea.addr, Ea.offset, here, readAt]
  · rw [ins, loadQ _ _ _ _ _ ready.live, here, next]

theorem stepAdd {base stop : Address} {s : Cpu} {i : Nat} (hi : i < offsets.length)
    (dst src : GPR) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .add .q (.reg dst) (.reg src), n⟩)
    (ready : Ready base stop s) (here : s.rip = site base i)
    (next : address (site base i) n = site base (i+1)) :
    Walk base stop [idle base i n] s
      (addAt s dst (s.regs.get src) (site base (i+1))) := by
  have here' : s.rip = atSite base ⟨i, hi⟩ := by
    rw [here]
    simp [site, atSite, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  apply atStep ready here'
  · rw [ins]
    simp [observe, here, idle]
  · rw [ins, addEffect _ _ _ _ ready.live, here, next]

theorem stepShift {base stop : Address} {s : Cpu} {i : Nat} (hi : i < offsets.length)
    (kind : ShiftKind) (dst : GPR) (count : BitVec 8) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.shift kind .q (.reg dst) (.imm8 count), n⟩)
    (ready : Ready base stop s) (here : s.rip = site base i)
    (next : address (site base i) n = site base (i+1))
    (nonzero : Flags.shiftCount .q count ≠ 0) :
    Walk base stop [idle base i n] s
      (shifted s kind dst (Flags.shiftCount .q count) (site base (i+1))) := by
  have here' : s.rip = atSite base ⟨i, hi⟩ := by
    rw [here]
    simp [site, atSite, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  apply atStep ready here'
  · rw [ins]
    simp [observe, here, idle]
  · rw [ins, shiftEffect _ _ _ _ _ ready.live nonzero, here, next]


theorem readySet {base stop : Address} {s : Cpu} (h : Ready base stop s)
    (d : GPR) (v pc : Val) : Ready base stop (set s d v pc) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem readyAdd {base stop : Address} {s : Cpu} (h : Ready base stop s)
    (d : GPR) (v pc : Val) : Ready base stop (addAt s d v pc) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem readyShift {base stop : Address} {s : Cpu} (h : Ready base stop s)
    (kind : ShiftKind) (d : GPR) (count : Nat) (pc : Val) :
    Ready base stop (shifted s kind d count pc) :=
  ⟨h.loaded, h.live, h.apart⟩

@[simp] theorem addDF (s : Cpu) (d : GPR) (v pc : Val) :
    (addAt s d v pc).flags.df = s.flags.df := rfl

@[simp] theorem shiftDF (s : Cpu) (k : ShiftKind) (d : GPR) (n : Nat) (pc : Val) :
    (shifted s k d n pc).flags.df = s.flags.df := by
  cases k <;> cases n <;> rfl

@[simp] theorem setDF (s : Cpu) (d : GPR) (v pc : Val) :
    (set s d v pc).flags.df = s.flags.df := rfl

theorem shiftedRegisters (s : Cpu) (d : GPR) (n : Nat) (pc : Address) :
    (shifted s .shl d n pc).regs = s.regs.set d (s.regs.get d <<< n) := rfl

theorem shift128 (n : Nat) : BitVec.ofNat 64 n <<< (7 : Nat) = BitVec.ofNat 64 (128 * n) := by
  rw [BitVec.toNat_eq]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

def ringTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 9 7 (address b.conn ringBaseOffset), idle base 10 3,
    readAt base 11 7 (address b.conn capacityOffset), idle base 12 4, idle base 13 3,
    readAt base 14 7 (address b.conn headOffset), idle base 15 4, idle base 16 3]


abbrev Kept (a t : Cpu) (changed : List GPR) : Prop :=
  ∀ r, r ∉ changed → t.regs.get r = a.regs.get r

theorem domainOf {a t : Cpu} {changed : List GPR} (kept : Kept a t changed)
    (bounds : ∀ r ∈ changed, r = .rsi ∨ r = .rdi ∨ r = .r11)
    (df : t.flags.df = a.flags.df) (bits : t.oracle.bits = a.oracle.bits)
    (fr : {t with
       regs := a.regs
       flags := a.flags
       rip := a.rip
       mem := a.mem
       oracle := a.oracle} = a) : controlled a t := by
  refine ⟨kept .rsp (by intro h; have := bounds .rsp h; simp at this),
    kept .rdx (by intro h; have := bounds .rdx h; simp at this), ?_, df, bits, fr⟩
  intro r _ _ s d _ _ _ e _
  apply kept
  intro h
  rcases bounds r h with new | new | new
  · exact s new
  · exact d new
  · exact e new

theorem ringBase {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 9)
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (state : a.regs.rdi = s.layout.state) (nonempty : 0 < s.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) ([(readAt l.actualEntry 9 7 (address s.layout.conn ringBaseOffset)), idle l.actualEntry 10 3]) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 11 ∧
      t.mem = a.mem ∧ t.regs.rsi = s.layout.ring ∧ Kept a t [.rsi] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let b := s.layout

  let a1 := set a .rsi (.ofNat 64 b.ringOffset) (site base 10)
  let a2 := addAt a1 .rsi b.state (site base 11)
  have a1r : Ready base stop a1 := readySet ready ..
  have readRing : a.mem.readSize .q (address b.conn ringBaseOffset) = .ofNat 64 b.ringOffset :=
    (loadedWord h (.inl (fit_conn h.wellFormed (by decide)
      (by change 2192 + 8 ≤ 2520; decide))) mem).trans (h.layout.ring nonempty)
  have load1 := stepLoad (i := 9) (by decide) .rsi .rax 2192 7 rfl ready here (address_add base 38 7)
  have p1 : Walk base stop [readAt base 9 7 (address b.conn ringBaseOffset)] a a1 := by
    change Walk base stop [readAt base 9 7 (a.regs.rax + 2192#64)] a
      (set a .rsi (a.mem.readSize .q (a.regs.rax + 2192#64)) (site base 10)) at load1
    rw [conn, show s.layout.conn + 2192#64 = address b.conn ringBaseOffset by rfl, readRing] at load1
    exact load1
  have p2 : Walk base stop [idle base 10 3] a1 a2 := by
    have add := stepAdd (i := 10) (by decide) .rsi .rdi 3 rfl a1r rfl (address_add base 45 3)
    rw [show a1.regs.get .rdi = b.state from state] at add
    exact add
  have ring : a2.regs.rsi = b.ring := by
    change BitVec.ofNat 64 b.ringOffset + b.state = b.ring
    exact BitVec.add_comm _ _

  have kept : Kept a a2 [.rsi] := by
    intro r hr
    cases r <;> simp_all [a2, a1, addAt, set, flagsAt, Regs.get, Regs.set]
  exact ⟨a2, p1.append p2, readyAdd a1r .., rfl, rfl, ring, kept,
    domainOf kept (by simp) (addDF ..) rfl rfl⟩

theorem ringEnd {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 11)
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (ring : a.regs.rsi = s.layout.ring) (nonempty : 0 < s.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) ([readAt l.actualEntry 11 7 (address s.layout.conn capacityOffset), idle l.actualEntry 12 4, idle l.actualEntry 13 3]) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 14 ∧
      t.mem = a.mem ∧ t.regs.r11 = address s.layout.ring (recordSize * s.layout.capacity) ∧ Kept a t [.r11] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let b := s.layout

  let a1 := set a .r11 (.ofNat 64 b.capacity) (site base 12)
  let a2 := shifted a1 .shl .r11 7 (site base 13)
  let t := addAt a2 .r11 b.ring (site base 14)
  have a1r : Ready base stop a1 := readySet ready ..
  have a2r : Ready base stop a2 := readyShift a1r ..
  have readCap : a.mem.readSize .q (address b.conn capacityOffset) = .ofNat 64 b.capacity :=
    (loadedWord h (.inl (fit_conn h.wellFormed (by decide)
      (by change 2200 + 8 ≤ 2520; decide))) mem).trans (h.layout.capacity nonempty)
  have load3 := stepLoad (i := 11) (by decide) .r11 .rax 2200 7 rfl ready here (address_add base 48 7)
  have p3 : Walk base stop [readAt base 11 7 (address b.conn capacityOffset)] a a1 := by
    change Walk base stop [readAt base 11 7 (a.regs.rax + 2200#64)] a
      (set a .r11 (a.mem.readSize .q (a.regs.rax + 2200#64)) (site base 12)) at load3
    rw [conn, show b.conn + 2200#64 = address b.conn capacityOffset by rfl, readCap] at load3
    exact load3
  have p4 : Walk base stop [idle base 12 4] a1 a2 :=
    stepShift (i := 12) (by decide) .shl .r11 7 4 rfl a1r rfl (address_add base 55 4) (by decide)
  have p5 : Walk base stop [idle base 13 3] a2 t := by
    have add := stepAdd (i := 13) (by decide) .r11 .rsi 3 rfl a2r rfl (address_add base 59 3)
    rw [show a2.regs.get .rsi = b.ring from ring] at add
    exact add

  have kept : Kept a t [.r11] := by
    intro r hr
    cases r <;> simp_all [t, a2, a1, addAt, shiftedRegisters, set, flagsAt, Regs.get, Regs.set]
  have endReg : t.regs.r11 = address b.ring (recordSize * b.capacity) := by
    change ((BitVec.ofNat 64 b.capacity) <<< (7 : Nat)) + b.ring = _
    rw [shift128]
    exact BitVec.add_comm _ _
  exact ⟨t, p3.append (p4.append p5), readyAdd a2r .., rfl, rfl, endReg, kept,
    domainOf kept (by simp) ((addDF ..).trans (shiftDF ..)) rfl rfl⟩

theorem ringHead {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 14)
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (ring : a.regs.rsi = s.layout.ring) (nonempty : 0 < s.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) ([readAt l.actualEntry 14 7 (address s.layout.conn headOffset), idle l.actualEntry 15 4, idle l.actualEntry 16 3]) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 17 ∧
      t.mem = a.mem ∧ t.regs.rdi = s.layout.slot 0 ∧ Kept a t [.rdi] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let b := s.layout

  let a1 := set a .rdi (.ofNat 64 b.head) (site base 15)
  let a2 := shifted a1 .shl .rdi 7 (site base 16)
  let t := addAt a2 .rdi b.ring (site base 17)
  have a1r : Ready base stop a1 := readySet ready ..
  have a2r : Ready base stop a2 := readyShift a1r ..
  have readHead : a.mem.readSize .q (address b.conn headOffset) = .ofNat 64 b.head :=
    (loadedWord h (.inl (fit_conn h.wellFormed (by decide)
      (by change 2208 + 8 ≤ 2520; decide))) mem).trans (h.layout.head nonempty)
  have load6 := stepLoad (i := 14) (by decide) .rdi .rax 2208 7 rfl ready here (address_add base 62 7)
  have p6 : Walk base stop [readAt base 14 7 (address b.conn headOffset)] a a1 := by
    change Walk base stop [readAt base 14 7 (a.regs.rax + 2208#64)] a
      (set a .rdi (a.mem.readSize .q (a.regs.rax + 2208#64)) (site base 15)) at load6
    rw [conn, show b.conn + 2208#64 = address b.conn headOffset by rfl, readHead] at load6
    exact load6
  have p7 : Walk base stop [idle base 15 4] a1 a2 :=
    stepShift (i := 15) (by decide) .shl .rdi 7 4 rfl a1r rfl (address_add base 69 4) (by decide)
  have p8 : Walk base stop [idle base 16 3] a2 t := by
    have add := stepAdd (i := 16) (by decide) .rdi .rsi 3 rfl a2r rfl (address_add base 73 3)
    rw [show a2.regs.get .rsi = b.ring from ring] at add
    exact add

  have kept : Kept a t [.rdi] := by
    intro r hr
    cases r <;> simp_all [t, a2, a1, addAt, shiftedRegisters, set, flagsAt, Regs.get, Regs.set]
  have headReg : t.regs.rdi = b.slot 0 := by
    rw [slot_zero h.wellFormed nonempty]
    change (BitVec.ofNat 64 b.head <<< (7 : Nat)) + b.ring = _
    rw [shift128]
    exact BitVec.add_comm _ _
  exact ⟨t, p6.append (p7.append p8), readyAdd a2r .., rfl, rfl, headReg, kept,
    domainOf kept (by simp) ((addDF ..).trans (shiftDF ..)) rfl rfl⟩


theorem ringStart {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 9)
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (state : a.regs.rdi = s.layout.state) (nonempty : 0 < s.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) (ringTrace l.actualEntry s.layout) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 17 ∧
      t.mem = a.mem ∧ t.regs.rsi = s.layout.ring ∧
      t.regs.r11 = address s.layout.ring (recordSize * s.layout.capacity) ∧
      t.regs.rdi = s.layout.slot 0 ∧ t.regs.r8 = a.regs.r8 ∧ t.regs.r9 = a.regs.r9 ∧
      t.regs.r10 = a.regs.r10 ∧ controlled a t := by
  obtain ⟨b, wb, rb, pb, mb, ring, kb, fb⟩ := ringBase h ready here mem conn state nonempty
  have bc : b.regs.rax = s.layout.conn := (kb .rax (by simp)).trans conn
  obtain ⟨c, wc, rc, pc, mc, last, kc, fc⟩ :=
    ringEnd h rb pb (mb.trans mem) bc ring nonempty
  have cr : c.regs.rsi = s.layout.ring := (kc .rsi (by simp)).trans ring
  have cc : c.regs.rax = s.layout.conn := (kc .rax (by simp)).trans bc
  obtain ⟨t, wt, rt, pt, mt, head, kt, ft⟩ :=
    ringHead h rc pc (mc.trans (mb.trans mem)) cc cr nonempty
  refine ⟨t, wb.append (wc.append wt), rt, pt, mt.trans (mc.trans mb),
    (kt .rsi (by simp)).trans cr, (kt .r11 (by simp)).trans last,
    head, ?_, ?_, ?_, controlledTrans fb (controlledTrans fc ft)⟩
  · exact (kt .r8 (by simp)).trans ((kc .r8 (by simp)).trans (kb .r8 (by simp)))
  · exact (kt .r9 (by simp)).trans ((kc .r9 (by simp)).trans (kb .r9 (by simp)))
  · exact (kt .r10 (by simp)).trans ((kc .r10 (by simp)).trans (kb .r10 (by simp)))

end Quic.CryptoUnacked.X86_64
