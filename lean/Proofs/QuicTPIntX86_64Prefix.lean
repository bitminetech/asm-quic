import Expected.QuicTPIntX86_64Prefix
import Proofs.QuicTPIntX86_64Fetch
import Expected.QuicTPIntX86_64PrefixTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem writeOutside (m : Mem) (base addr value : Val) (n : Nat)
    (outside : ∀ i < n, addr ≠ address base i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have head : addr ≠ base := by simpa [address] using outside 0 (by omega)
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ head]
    intro i hi
    unfold address at *
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside _ (by omega)

theorem foldOutside (m : Mem) (xs : List (Val × Val)) (a : Val)
    (outside : ∀ p ∈ xs, ∀ j < 8, a ≠ address p.1 j) :
    (writeWords m xs).read a = m.read a := by
  induction xs generalizing m with
  | nil => rfl
  | cons p ps ih =>
    change (writeWords (m.writeSize .q p.1 p.2) ps).read a = _
    rw [ih _ (fun q hq => outside q (List.mem_cons_of_mem _ hq))]
    exact writeOutside _ _ _ _ _ (outside p List.mem_cons_self)

private theorem pushReg (s : Cpu) (g : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg g), len⟩ s =
      {s with
        regs := {s.regs with rsp := s.regs.rsp - 8}
        mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.regs.get g), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.push,
    Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.get, Regs.set, Value.writeView]

private theorem loadReg (s : Cpu) (g src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg g) (.mem {base := some src}), len⟩ s =
      (s.setReg .q g (s.mem.readSize .q (s.regs.get src))).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Ea.addr, Ea.offset]

private theorem fullMask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes

private theorem moveReg (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Value.trunc, fullMask]

private theorem immediateSub (s : Cpu) (register : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg register) (.imm n), len⟩ s =
      (((s.setFlags (Flags.sub .q (s.regs.get register) n s.flags)).setReg .q register
        (s.regs.get register - n)).setRip (s.rip + BitVec.ofNat 64 len)) := by
  change (if s.stopped then s else
    (((s.setFlags (Flags.sub .q (s.getReg .q register) (Value.trunc .q n) s.flags)).setReg .q register
      (Flags.subResult .q (s.getReg .q register) (Value.trunc .q n))).setRip (s.rip + BitVec.ofNat 64 len))) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Flags.subResult, Value.trunc, fullMask]

private theorem subStack (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp - 104}, flags := Flags.sub .q s.regs.rsp 104 s.flags, rip := s.rip + 4} := by
  rw [immediateSub s _ _ _ live]
  rfl

private theorem leaStack (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ s =
      (s.setReg .q .rsi (s.regs.rsp + 56)).setRip (s.rip + 5) := by
  simp [step, Cpu.stopped, live, Ea.offset, Regs.get]

private theorem callStep (s : Cpu) (displacement : Val) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 5#64 + displacement) = true) :
    step ⟨.call (.rel displacement), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + displacement) := by
  change (if s.stopped then s else
    if canonical (s.rip + 5#64 + displacement) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]


private theorem fetchSite (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (pc : s.rip = address base off) (image : memoryImage base s.mem = bytes)
    (h : off < 2^64) (decoded : decode (bytes.drop off) = some (.instruction i)) :
    fetch base s = some (.instruction i) := by
  unfold fetch
  rw [image, pc]
  have diff : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
  rwa [diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem savesInside (s : Cpu) (p : Val × Val) (hp : p ∈ saves s) (a : Val)
    (n : Nat) (outside : apart a n (stackBase s) 160) :
    ∀ i < n, ∀ j < 8, address a i ≠ address p.1 j := by
  have mk (g : GPR) (off : Nat) (ok : off+8 ≤ 160) (eq : p = (address (stackBase s) off, s.regs.get g)) :
      ∀ i < n, ∀ j < 8, address a i ≠ address p.1 j := by
    subst p
    intro i hi j hj
    have addr : address (address (stackBase s) off) j = address (stackBase s) (off+j) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact outside i hi (off+j) (by omega)
  simp [saves, preserved, List.zipIdx] at hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · exact mk .rbx 152 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)
  · exact mk .rbp 144 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)
  · exact mk .r12 136 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)
  · exact mk .r13 128 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)
  · exact mk .r14 120 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)
  · exact mk .r15 112 (by decide) (by rw [hp]; congr 1 <;> unfold address stackBase <;> bv_omega)

private theorem savedImage (base : Val) (s : Cpu) (n : Nat) (entry : PrefixEntry base s) :
    memoryImage base (writeWords s.mem ((saves s).take n)) = bytes := by
  rw [← entry.image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact foldOutside _ _ _ (fun p hp => savesInside s p (List.mem_of_mem_take hp) base _ entry.codeStack
    i (List.mem_range.mp hi))

theorem savedRead (s : Cpu) (a : Val) (outside : apart a 8 (stackBase s) 160) :
    (writeWords s.mem (saves s)).readSize .q a = s.mem.readSize .q a := by
  apply Mem.readN_congr
  intro i hi
  exact foldOutside _ _ _ (fun p hp => savesInside s p hp a 8 outside i hi)

private theorem prefix_runs (base : Val) (s : Cpu) (e : PrefixEntry base s) :
    ∃ t, Fetched base s (prefixPCs base) t ∧ AddressFetched base s (prefixEvents base s) t ∧
      t.rip = widthBase base ∧ t.ms = none ∧
      t.mem = (writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39) ∧
      t.regs.rsp = stackBase s ∧ t.regs.rdi = s.regs.rsi ∧
      t.regs.rsi = stackBase s + 64 ∧
      t.regs.r12 = s.mem.readSize .q s.regs.rsi ∧
      t.regs.r13 = s.mem.readSize .q s.regs.rdi ∧
      t.regs.r14 = s.mem.readSize .q s.regs.rdx ∧
      t.regs.r15 = s.regs.rcx ∧ t.flags.df = s.flags.df := by
  let frame := writeWords s.mem (saves s)
  let flags := Flags.sub .q (s.regs.rsp - 48) 104 s.flags
  let st1 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := writeWords s.mem ((saves s).take 1), rip := address base 1}
  let st2 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 16}, mem := writeWords s.mem ((saves s).take 2), rip := address base 2}
  let st3 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 24}, mem := writeWords s.mem ((saves s).take 3), rip := address base 4}
  let st4 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 32}, mem := writeWords s.mem ((saves s).take 4), rip := address base 6}
  let st5 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 40}, mem := writeWords s.mem ((saves s).take 5), rip := address base 8}
  let st6 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 48}, mem := writeWords s.mem ((saves s).take 6), rip := address base 10}

  let st7 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 152}, mem := frame, flags, rip := address base 14}
  let st8 := {st7 with regs := {st7.regs with r13 := s.mem.readSize .q s.regs.rdi}, rip := address base 17}
  let st9 := {st8 with regs := {st8.regs with r12 := s.mem.readSize .q s.regs.rsi}, rip := address base 20}
  let st10 := {st9 with regs := {st9.regs with r14 := s.mem.readSize .q s.regs.rdx}, rip := address base 23}
  let st11 := {st10 with regs := {st10.regs with r15 := s.regs.rcx}, rip := address base 26}
  let st12 := {st11 with regs := {st11.regs with rdi := s.regs.rsi}, rip := address base 29}
  let st13 := {st12 with regs := {st12.regs with rsi := stackBase s + 64}, rip := address base 34}
  let t := {st13 with regs := {st13.regs with rsp := stackBase s}, mem := frame.writeSize .q (stackBase s) (address base 39), rip := widthBase base}
  have outside : memoryImage base frame = bytes := savedImage base s 6 e
  have id := savedRead s s.regs.rdi e.idStack
  have value := savedRead s s.regs.rsi e.valueStack
  have cap := savedRead s s.regs.rdx e.capacityStack
  have startPC : s.rip = address base 0 := by simpa [address] using e.initialPC
  have ex0 : step ⟨.push .q (.reg .rbx), 1⟩ s = st1 := by
    rw [pushReg s .rbx _ e.live, e.initialPC]
    simp only [st1, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl
  have ex1 : step ⟨.push .q (.reg .rbp), 1⟩ st1 = st2 := by
    rw [pushReg st1 .rbp _ e.live]
    simp only [st1, st2, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl
  have ex2 : step ⟨.push .q (.reg .r12), 2⟩ st2 = st3 := by
    rw [pushReg st2 .r12 _ e.live]
    simp only [st2, st3, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl
  have ex3 : step ⟨.push .q (.reg .r13), 2⟩ st3 = st4 := by
    rw [pushReg st3 .r13 _ e.live]
    simp only [st3, st4, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl
  have ex4 : step ⟨.push .q (.reg .r14), 2⟩ st4 = st5 := by
    rw [pushReg st4 .r14 _ e.live]
    simp only [st4, st5, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl
  have ex5 : step ⟨.push .q (.reg .r15), 2⟩ st5 = st6 := by
    rw [pushReg st5 .r15 _ e.live]
    simp only [st5, st6, address, BitVec.add_assoc, BitVec.sub_sub]
    rfl

  have ex6 : step ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ st6 = st7 := by
    rw [subStack st6 e.live]
    simp only [st6, st7, flags, address, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have ex7 : step ⟨.mov .q (.reg .r13) (.mem {base := some .rdi}), 3⟩ st7 = st8 := by
    rw [loadReg st7 _ _ _ e.live]
    simp only [st8, st7, Regs.get, Cpu.setReg, Cpu.setRip, Value.writeView,
      Regs.set, address, BitVec.add_assoc, frame]
    rw [id]
    rfl
  have ex8 : step ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩ st8 = st9 := by
    rw [loadReg st8 _ _ _ e.live]
    simp only [st9, st8, st7, Regs.get, Cpu.setReg, Cpu.setRip, Value.writeView,
      Regs.set, address, BitVec.add_assoc, frame]
    rw [value]
    rfl
  have ex9 : step ⟨.mov .q (.reg .r14) (.mem {base := some .rdx}), 3⟩ st9 = st10 := by
    rw [loadReg st9 _ _ _ e.live]
    simp only [st10, st9, st8, st7, Regs.get, Cpu.setReg, Cpu.setRip, Value.writeView,
      Regs.set, address, BitVec.add_assoc, frame]
    rw [cap]
    rfl
  have ex10 : step ⟨.mov .q (.reg .r15) (.reg .rcx), 3⟩ st10 = st11 := by
    rw [moveReg st10 _ _ _ e.live]
    simp only [st10, st11, Regs.get, Cpu.setReg, Cpu.setRip, Value.writeView,
      Regs.set, address, BitVec.add_assoc]
    rfl
  have ex11 : step ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩ st11 = st12 := by
    rw [moveReg st11 _ _ _ e.live]
    simp only [st11, st12, Regs.get, Cpu.setReg, Cpu.setRip, Value.writeView,
      Regs.set, address, BitVec.add_assoc]
    rfl

  have ex12 : step ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ st12 = st13 := by
    rw [leaStack st12 e.live]
    simp only [st13, st12, st11, st10, st9, st8, st7, Cpu.setReg, Cpu.setRip,
      Value.writeView, Regs.set, address, BitVec.add_assoc]
    have rsp : s.regs.rsp - 152 + 56 = stackBase s + 64 := by unfold stackBase; bv_omega
    rw [rsp]
    rfl
  have destination : address base 34 + 5 - 0x5307 = widthBase base := by
    unfold address widthBase
    bv_omega
  have jump : address base 34 + 5#64 + (-0x5307 : Val) = widthBase base := by
    unfold address widthBase
    bv_omega
  have ex13 : step ⟨.call (.rel (-0x5307)), 5⟩ st13 = t := by
    rw [callStep st13 _ e.live (by change canonical (address base 34+5#64+(-0x5307 : Val)) = true; rw [jump]; exact e.widthTarget)]
    have returnPC : address base 34 + 5#64 = address base 39 := by unfold address; bv_omega
    have jumpReturn : address base 39 + (-0x5307 : Val) = widthBase base := by
      rw [← returnPC]
      exact jump
    have allocated : (152 : Val) + BitVec.ofNat 64 Size.q.bytes = 160 := by decide
    simp only [t, st13, st12, st11, st10, st9, st8, st7, jump, jumpReturn, Cpu.push,
      Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.get, Value.writeView, Regs.set, BitVec.sub_sub,
      Bool.false_eq_true, if_false, returnPC, allocated, stackBase]
  have next (a b : Cpu) (i : Instr) (off : Nat) {trace : List Val} {events : List Observation}
      (live : a.ms = none) (pc : a.rip = address base off) (image : memoryImage base a.mem = bytes)
      (small : off < 2^64) (decoded : decode (bytes.drop off) = some (.instruction i))
      (effect : step i a = b)
      (tail : Fetched base b trace t ×' AddressFetched base b events t) :
      Fetched base a (address base off :: trace) t ×' AddressFetched base a (observeWrapper a i ++ events) t := by
    have found := fetchSite base a off i pc image small decoded
    exact ⟨pc ▸ .next live found (effect.symm ▸ tail.1), .next live found (effect.symm ▸ tail.2)⟩
  have walk :=
    next s st1 _ 0 e.live startPC e.image (by decide) (by decide +kernel) ex0 <|
    next st1 st2 _ 1 e.live rfl (savedImage base s 1 e) (by decide) (by decide +kernel) ex1 <|
    next st2 st3 _ 2 e.live rfl (savedImage base s 2 e) (by decide) (by decide +kernel) ex2 <|
    next st3 st4 _ 4 e.live rfl (savedImage base s 3 e) (by decide) (by decide +kernel) ex3 <|
    next st4 st5 _ 6 e.live rfl (savedImage base s 4 e) (by decide) (by decide +kernel) ex4 <|
    next st5 st6 _ 8 e.live rfl (savedImage base s 5 e) (by decide) (by decide +kernel) ex5 <|
    next st6 st7 _ 10 e.live rfl (savedImage base s 6 e) (by decide) (by decide +kernel) ex6 <|
    next st7 st8 _ 14 e.live rfl outside (by decide) (by decide +kernel) ex7 <|
    next st8 st9 _ 17 e.live rfl outside (by decide) (by decide +kernel) ex8 <|
    next st9 st10 _ 20 e.live rfl outside (by decide) (by decide +kernel) ex9 <|
    next st10 st11 _ 23 e.live rfl outside (by decide) (by decide +kernel) ex10 <|
    next st11 st12 _ 26 e.live rfl outside (by decide) (by decide +kernel) ex11 <|
    next st12 st13 _ 29 e.live rfl outside (by decide) (by decide +kernel) ex12 <|
    next st13 t _ 34 e.live rfl outside (by decide) (by decide +kernel) ex13 ⟨.done t,.done t⟩

  refine ⟨t,walk.1,?_,rfl,e.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have events := walk.2
  simpa [startPC,prefixEvents,observeWrapper,Ea.addr,Ea.offset,Regs.get,st1,st2,st3,st4,st5,st6,st7,
    st8,st9,st10,st11,st12,st13,BitVec.sub_sub,stackBase] using events

theorem prefix_equal : PrefixExpected := by
  intro base s e
  obtain ⟨t,fetched,_,facts⟩ := prefix_runs base s e
  exact ⟨t,fetched,facts⟩

theorem prefix_trace_equal : PrefixTraceExpected := by
  intro base s e
  obtain ⟨t,fetched,observed,_⟩ := prefix_runs base s e
  exact ⟨t,fetched,observed⟩

end Quic.TPInt.X86_64
