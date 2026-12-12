import Proofs.QuicCryptoUnackedX86Loop

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def ApartWords (read write : Address) : Prop :=
  ∀ i < 8, ∀ j < 8, address read i ≠ address write j

theorem readWordOther (m : Mem) (p q v : Address) (apart : ApartWords q p) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  apply Mem.readN_congr
  intro i hi
  apply writeN_other
  exact apart i hi

theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_other _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


theorem byteInside {r : Region} (valid : r.Valid) {i : Nat} (off : i < r.size) :
    r.Contains (address r.base i) :=
  Fits.contains (address_fits _ valid i 1 (by decide) (by omega)) (by decide)

theorem stackExtent {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    (Region.mk (s.machine.regs.rsp - 8) 16).Valid := by
  have geom := h.geometry.2.2.1
  cases os <;> simpa [stackRegion, OS.profile, key, publicKey] using geom

theorem stackFull {os : OS} {l : Load os.profile} {s : Guest} :
    stackRegion os.profile (key (os := os) l s) = ⟨s.machine.regs.rsp - 8, 16⟩ := by
  cases os <;> simp [stackRegion, OS.profile, key, publicKey]

theorem resultStackApart {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∀ j < 8, ∀ i < 16, address s.layout.result j ≠ address (s.machine.regs.rsp - 8) i := by
  intro j hj i hi eq
  have result : s.layout.resultRegion.Contains (address s.layout.result j) :=
    byteInside h.wellFormed.resultValid hj
  have stack : (stackRegion os.profile (key (os := os) l s)).Contains (address s.layout.result j) := by
    rw [stackFull, eq]
    exact byteInside (stackExtent h) hi
  exact h.geometry.2.2.2.1 _ (by simp) _ result stack

theorem preserveImageOutput {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {m : Mem} (img : HasImage l.actualEntry m) (v : Val) :
    HasImage l.actualEntry (m.writeSize .q s.layout.result v) := by
  apply keepImage img
  intro i hi j hj eq
  have result : s.layout.resultRegion.Contains (address s.layout.result j) :=
    byteInside h.wellFormed.resultValid hj
  have code : (Region.mk l.actualEntry x86Image.length).Contains (address s.layout.result j) := by
    rw [eq]
    apply byteInside h.geometry.1
    rwa [imageLinked] at hi
  exact h.geometry.2.2.2.1 _ (by simp [key, publicKey]) _ result code

theorem outputKeepsStack {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    (m : Mem) (v : Val) (k : Nat) (slot : k ≤ 8) :
    (m.writeSize .q s.layout.result v).readSize .q (address (s.machine.regs.rsp - 8) k) =
      m.readSize .q (address (s.machine.regs.rsp - 8) k) := by
  apply readWordOther
  intro i hi j hj
  rw [address_add]
  exact (resultStackApart h j hj (k+i) (by omega)).symm

theorem savedKeepsReturn {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    (savedMemory s.machine).readSize .q s.machine.regs.rsp = returnPC l := by
  rw [← h.returnWord]
  apply readWordOther
  intro i hi j hj eq
  change s.machine.regs.rsp + BitVec.ofNat 64 i =
    s.machine.regs.rsp - 8#64 + BitVec.ofNat 64 j at eq
  bv_omega

def stored (a : Cpu) (p v pc : Val) : Cpu :=
  {a with mem := a.mem.writeSize .q p v, rip := pc}

theorem writeOutput {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 40)
    (out : a.regs.rdx = s.layout.result)
    (v : Val) (value : a.regs.r9 = v) :
    let t := stored a s.layout.result v (site l.actualEntry 41)
    Walk l.actualEntry (returnPC l) [writeAt l.actualEntry 40 3 s.layout.result] a t ∧
      Ready l.actualEntry (returnPC l) t ∧ controlled a t := by
  intro t
  have p : Walk l.actualEntry (returnPC l) [writeAt l.actualEntry 40 3 s.layout.result] a t := by
    apply stepLocal (i := 40) (by decide) ready here
      (ins := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩) rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, out, here, writeAt]
    · have next : a.rip + 3#64 = site l.actualEntry 41 := here ▸ address_add l.actualEntry 151 3
      simp [step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
        Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, out, value, next, t, stored]
      have trim : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      rw [trim]
  exact ⟨p, ⟨preserveImageOutput h ready.loaded v, ready.live, ready.apart⟩,
    ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩⟩

def zeroed (a : Cpu) (pc : Address) : Cpu :=
  set (flagsAt a.undefBit.2 (Flags.logic .d 0 a.undefBit.1 a.flags) pc) .rax 0 pc

theorem zeroStatus {base stop : Address} {a : Cpu}
    (ready : Ready base stop a) (here : a.rip = site base 41) :
    Walk base stop [idle base 41 2] a (zeroed a (site base 42)) ∧
      Ready base stop (zeroed a (site base 42)) ∧ controlled a (zeroed a (site base 42)) := by
  have p : Walk base stop [idle base 41 2] a (zeroed a (site base 42)) := by
    apply stepLocal (i := 41) (by decide) ready here
      (ins := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) rfl
    · simp [observe, idle, here]
    · have next : a.rip + 2#64 = site base 42 := here ▸ address_add base 154 2
      simp [step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        Value.trunc, Value.writeView, next, zeroed, flagsAt, set]
  have keep : Kept a (zeroed a (site base 42)) [.rax] := by
    intro r no
    cases r <;> first | rfl | exact False.elim (no (by simp))
  exact ⟨p, ⟨ready.loaded, ready.live, ready.apart⟩, keepControlled keep (by simp) rfl rfl rfl⟩

theorem restored {base stop : Address} {a : Cpu}
    (ready : Ready base stop a) (here : a.rip = site base 42)
    {rsp rbx : Val} (sp : a.regs.rsp + 8#64 = rsp) (slot : a.mem.readSize .q a.regs.rsp = rbx) :
    let t := set (set a .rsp rsp (site base 43)) .rbx rbx (site base 43)
    Walk base stop [readAt base 42 1 a.regs.rsp] a t ∧ Ready base stop t := by
  intro t
  refine ⟨?_, ⟨ready.loaded, ready.live, ready.apart⟩⟩
  apply stepLocal (i := 42) (by decide) ready here
    (ins := ⟨.pop .q (.reg .rbx), 1⟩) rfl
  · simp [observe, readAt, here]
  · have next : a.rip + 1#64 = site base 43 := here ▸ address_add base 156 1
    simp [step, Cpu.stopped, ready.live, Op.lockIllegal, Cpu.popValue, Cpu.readMem,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Size.bytes,
      Value.trunc, Size.mask, Value.writeView, slot, sp, next, t, set]

theorem returned {base stop : Address} {a : Cpu}
    (ready : Ready base stop a) (here : a.rip = site base 43)
    (slot : a.mem.readSize .q a.regs.rsp = stop) (safe : canonical stop = true) :
    let t := set a .rsp (a.regs.rsp + 8#64) stop
    Walk base stop [readAt base 43 1 a.regs.rsp] a t := by
  intro t
  apply stepLocal (i := 43) (by decide) ready here (ins := ⟨.ret, 1⟩) rfl
  · simp [observe, readAt, here]
  · simp [step, Cpu.stopped, ready.live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Value.writeView, slot, safe, t, set]


def finishTrace (k : Public) : List Access :=
  [writeAt k.entry 40 3 k.layout.result, idle k.entry 41 2,
    readAt k.entry 42 1 (k.stack - 8), readAt k.entry 43 1 k.stack]

theorem popReturn {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 42)
    (sp : a.regs.rsp = s.machine.regs.rsp - 8)
    (word0 : a.mem.readSize .q a.regs.rsp = s.machine.regs.rbx)
    (word1 : a.mem.readSize .q s.machine.regs.rsp = returnPC l) :
    ∃ t, Walk l.actualEntry (returnPC l)
      [readAt l.actualEntry 42 1 (s.machine.regs.rsp - 8), readAt l.actualEntry 43 1 s.machine.regs.rsp] a t ∧
      t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rax = a.regs.rax ∧
      t.regs.rsp = s.machine.regs.rsp + 8 ∧ t.regs.rbx = s.machine.regs.rbx ∧
      (∀ r, r ≠ .rsp → r ≠ .rbx → t.regs.get r = a.regs.get r) ∧
      t.flags = a.flags ∧ t.oracle = a.oracle ∧
      {t with regs := a.regs, rip := a.rip} = a ∧ t.mem = a.mem := by
  let base := l.actualEntry
  let stop := returnPC l
  let d := set (set a .rsp s.machine.regs.rsp (site base 43))
    .rbx s.machine.regs.rbx (site base 43)
  let t := set d .rsp (d.regs.rsp + 8#64) stop
  have inc : a.regs.rsp + 8#64 = s.machine.regs.rsp := by rw [sp]; bv_omega
  obtain ⟨pd, rd⟩ := restored ready here inc word0
  have pt := returned rd (rfl : d.rip = site base 43) word1 h.canonicalReturn
  refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · simpa only [sp] using pd.append pt
  · intro r rsp rbx
    cases r <;> (first | contradiction | rfl)

theorem writeAndZero {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 40)
    (out : a.regs.rdx = s.layout.result) (v : Val) (value : a.regs.r9 = v) :
    ∃ t, Walk l.actualEntry (returnPC l) [writeAt l.actualEntry 40 3 s.layout.result,
      idle l.actualEntry 41 2] a t ∧ Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry 42 ∧ t.mem = a.mem.writeSize .q s.layout.result v ∧
      t.regs.rax = 0 ∧ Kept a t [.rax] ∧ controlled a t := by
  let b := stored a s.layout.result v (site l.actualEntry 41)
  let t := zeroed b (site l.actualEntry 42)
  obtain ⟨pb, rb, cb⟩ := writeOutput h ready here out v value
  obtain ⟨pc, rc, cc⟩ := zeroStatus rb (rfl : b.rip = site l.actualEntry 41)
  have keep : Kept a t [.rax] := by
    intro r no
    cases r <;> first | rfl | exact False.elim (no (by simp))
  exact ⟨t, pb.append pc, rc, rfl, rfl, rfl, keep, controlledTrans cb cc⟩

theorem publish {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 40)
    (mem : a.mem = savedMemory s.machine) (out : a.regs.rdx = s.layout.result)
    (sp : a.regs.rsp = s.machine.regs.rsp - 8) {best : UInt64} (value : a.regs.r9 = best.toBitVec) :
    ∃ t, Walk l.actualEntry (returnPC l) (finishTrace (key (os := os) l s)) a t ∧
      t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.machine.regs.rsp + 8 ∧ t.regs.rbx = s.machine.regs.rbx ∧
      (∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .rax → t.regs.get r = a.regs.get r) ∧
      t.flags.df = a.flags.df ∧ t.oracle.bits = a.oracle.bits ∧
      {t with
        regs := a.regs
        rip := a.rip
        flags := a.flags
        oracle := a.oracle
        mem := a.mem} = a ∧
      t.mem = (savedMemory s.machine).writeSize .q s.layout.result best.toBitVec := by
  obtain ⟨m, wm, rm, pm, mm, zm, km, fm⟩ := writeAndZero h ready here out best.toBitVec value
  have msp : m.regs.rsp = s.machine.regs.rsp - 8 := fm.1.trans sp
  have word0 : m.mem.readSize .q m.regs.rsp = s.machine.regs.rbx := by
    rw [msp, mm]
    have k := outputKeepsStack h a.mem best.toBitVec 0 (by decide)
    rw [address_zero, mem] at k
    rw [mem, k]
    exact roundtrip_readSize_writeSize_q _ _ _
  have word1 : m.mem.readSize .q s.machine.regs.rsp = returnPC l := by
    have place : address (s.machine.regs.rsp - 8) 8 = s.machine.regs.rsp := by
      unfold address
      change s.machine.regs.rsp - 8#64 + 8#64 = s.machine.regs.rsp
      bv_omega
    rw [mm, ← place, outputKeepsStack h _ _ _ (by decide), place, mem, savedKeepsReturn h]
  obtain ⟨t, wt, pt, live, status, rsp, rbx, kt, flag, oracle, frame, tm⟩ :=
    popReturn h rm pm msp word0 word1
  obtain ⟨_, _, _, df, bits, preserve⟩ := fm
  refine ⟨t, wm.append wt, pt, live, status.trans zm, rsp, rbx, ?_,
    (congrArg Flags.df flag).trans df, (congrArg Oracle.bits oracle).trans bits, ?_,
    tm.trans (mm.trans (by rw [mem]))⟩
  · intro r noRsp noRbx noRax
    exact (kt r noRsp noRbx).trans (km r (by simp [noRax]))
  · let strip (c : Cpu) : Cpu :=
      {c with regs := a.regs, rip := a.rip, flags := a.flags, oracle := a.oracle, mem := a.mem}
    exact (congrArg strip frame).trans preserve

end Quic.CryptoUnacked.X86_64
