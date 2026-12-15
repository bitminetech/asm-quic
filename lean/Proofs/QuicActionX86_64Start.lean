import Proofs.QuicActionX86_64Loop

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def requested (s : Cpu) := s.mem.readSize .q (s.regs.rsi + 8)
def count (s : Cpu) := s.mem.readSize .q (s.regs.rdi + 16)
def extent (s : Cpu) := s.mem.readSize .q s.regs.rdi
def kind (s : Cpu) := s.mem.readSize .q s.regs.rsi

def prepared (k : Registered.Public) (s : Cpu) :=
  next21 k (next18 k (next14 k (next11 k (next7 k (next4 k (next0 k s))))))

variable {os : OS} {l : Load os.profile} {x : Input}

theorem first (h : Entry os l x) :
    let k := key (os := os) l x
    let t := prepared k x.cpu
    Walk k (beginTrace k) x.cpu t ∧ Ready k t ∧
      t.rip = address k.entry (if k.fits then 23 else 78) := by
  let k := key (os := os) l x
  let s := x.cpu
  have sc := scope h
  have rd := ready h
  have pc : s.rip = address k.entry 0 := h.pc.trans (address0 _).symm
  let a := next0 k s
  let b := next4 k a
  let c := next7 k b
  let d := next11 k c
  let e := next14 k d
  let f := next18 k e
  have ra : Ready k a := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have rb : Ready k b := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have rc : Ready k c := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have rd' : Ready k d := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have re : Ready k e := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have rf : Ready k f := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have run := ((((((step0 sc rd pc).append (step4 sc ra rfl)).append (step7 sc rb rfl)).append
    (step11 sc rc rfl)).append (step14 sc rd' rfl)).append (step18 sc re rfl)).append (step21 sc rf rfl)
  refine ⟨run, ⟨rd.live,rd.image,rd.stack,rd.ret⟩, ?_⟩
  have size : (extent s).toNat = x.extent := h.size
  have admitted : listHeader + (count s).toNat ≤ x.extent := h.geometry.admitted.1
  rw [← size] at admitted
  have eq : (extent s - (count s + 24)).toNat < (requested s).toNat ↔ ¬ k.fits := by
    change _ ↔ ¬ listHeader + (count s).toNat + (requested s).toNat ≤ x.extent
    rw [← size, Nat.not_le]
    exact remainingWord admitted
  change address k.entry (if (Flags.sub .q (extent s - (count s + 24)) (requested s) e.flags).cf
    then 78 else 23) = address k.entry (if k.fits then 23 else 78)
  rw [Quic.Rd8.X86_64.carry]
  simp only [decide_eq_true_eq, eq]
  by_cases fit : k.fits <;> simp [fit]

theorem small (h : Entry os l x) (notFit : ¬ (key (os := os) l x).fits) :
    let k := key (os := os) l x
    ∃ t, Walk k (traceAt k) x.cpu t ∧ t.regs.rax = 1 ∧ t.mem = x.cpu.mem ∧ (registered os).abi l x t := by
  let k := key (os := os) l x
  let s := prepared k x.cpu
  obtain ⟨p, rd, pc⟩ := first h
  rw [if_neg notFit] at pc
  let a := next78 k s
  have r : Ready k a := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have run := (step78 (scope h) rd pc).append (step83 (scope h) r rfl)
  refine ⟨next83 k a, ?_, rfl, rfl, rfl, h.active, rfl, rfl, rfl⟩
  dsimp only
  rw [traceAt, if_neg notFit]
  exact p.append run

structure Prepared (k : Registered.Public) (s t : Cpu) : Prop where
  ready : Ready k t
  pc : t.rip = address k.entry (if payloadWords k = 0 then 68 else 51)
  pointer : t.regs.r11 = address k.actions (k.actionOffset + 16)
  remaining : t.regs.r9 = BitVec.ofNat 64 (8 * payloadWords k)
  mem : t.mem.read = withHeader s.mem.read k (kind s)
  total : t.regs.r8 = BitVec.ofNat 64 (k.count + k.requested)
  offset : t.regs.rax = BitVec.ofNat 64 k.actionOffset
  listReg : t.regs.rdi = k.actions
  outReg : t.regs.rdx = k.output
  frame : preserved s t

theorem prepare (h : Entry os l x) (fit : (key (os := os) l x).fits) :
    let k := key (os := os) l x
    ∃ t, Walk k (beginTrace k ++ headTrace k) x.cpu t ∧ Prepared k x.cpu t := by
  let k := key (os := os) l x
  let s := prepared k x.cpu
  obtain ⟨p, rd, pc⟩ := first h
  rw [if_pos fit] at pc
  have sc := scope h
  have fits : k.actionOffset + k.requested ≤ k.extent := fit
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have valid : k.actions.toNat + k.extent ≤ 2^64 := h.geometry.listValid
  have off : 24 ≤ k.actionOffset := offsetGe k
  have size : (requested x.cpu).toNat = k.requested := rfl
  have cnt : (count x.cpu).toNat = k.count := rfl
  have offset : s.regs.rax = BitVec.ofNat 64 k.actionOffset := by
    change count x.cpu + 24#64 = BitVec.ofNat 64 (24 + (count x.cpu).toNat)
    rw [Nat.add_comm, BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  let a := next23 k s
  let b := next26 k a
  let c := next30 k b
  let d := next33 k c
  let e := next37 k d
  let f := next41 k e
  let g := next45 k f
  let z := next49 k g
  have ptr : b.regs.r11 = address k.actions k.actionOffset := by
    change k.actions + s.regs.rax = _
    rw [offset]; rfl
  have ptr' : c.regs.r11 + 8#64 = address k.actions (k.actionOffset + 8) := by
    change address b.regs.r11 8 = _
    rw [ptr, address_assoc]
  have low := inList h.geometry k.actionOffset (by change k.actionOffset + 8 ≤ k.extent; omega)
  have high := inList h.geometry (k.actionOffset+8) (by change k.actionOffset + 8 + 8 ≤ k.extent; omega)
  have ra : Ready k a := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have rb : Ready k b := ⟨rd.live,rd.image,rd.stack,rd.ret⟩
  have m1 := rb.store (ptr.symm ▸ low : StoreAt k b.regs.r11) b.regs.r9
  have rc : Ready k c := ⟨rd.live,m1.image,rd.stack,m1.ret⟩
  have m2 := rc.store (ptr'.symm ▸ high : StoreAt k (c.regs.r11 + 8)) c.regs.r10
  have rd' : Ready k d := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have re : Ready k e := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have rf : Ready k f := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have rg : Ready k g := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have p33 : Walk k [writeAt k.entry 33 4 (c.regs.r11 + 8#64)] c d := step33 sc rc rfl
  rw [ptr'] at p33
  have run := (((((((step23 sc rd pc).append (step26 sc ra rfl)).append (step30 sc rb rfl)).append
    p33).append (step37 sc rd' rfl)).append (step41 sc re rfl)).append
    (step45 sc rf rfl)).append (step49 sc rg rfl)
  rw [ptr] at run
  have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  refine ⟨z, p.append run, ⟨rd.live,m2.image,rd.stack,m2.ret⟩, ?_, ?_, ?_, ?_, ?_, offset, rfl,rfl, ⟨rfl,rfl⟩⟩
  · change address k.entry (if (Flags.sub .q (requested x.cpu) 16 f.flags).zf then 68 else 51) = _
    have eq : requested x.cpu = 16#64 ↔ payloadWords k = 0 := by
      rw [BitVec.toNat_eq, size]
      change k.requested = 16 ↔ _
      omega
    rw [zeroFlag]
    simp [eq]
    rfl
  · change address b.regs.r11 16 = _
    rw [ptr, address_assoc]
  · change requested x.cpu - 16#64 = _
    rw [len, ← size]
    bv_omega
  · change ((x.cpu.mem.writeSize .q b.regs.r11 (requested x.cpu)).writeSize .q
        (c.regs.r11 + 8#64) (kind x.cpu)).read = _
    rw [ptr, ptr', wordEffect _ _ _ high.valid, wordEffect _ _ _ low.valid]
    unfold withHeader
    change _ = writeWord (writeWord _ _ (BitVec.ofNat 64 k.requested)) _ _
    rw [← size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change count x.cpu + requested x.cpu = BitVec.ofNat 64 (k.count + k.requested)
    rw [BitVec.ofNat_add, ← size, ← cnt, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
    simp

end Quic.Action.X86_64
