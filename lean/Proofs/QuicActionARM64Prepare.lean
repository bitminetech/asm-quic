import Proofs.QuicActionARM64Entry
import Proofs.QuicActionARM64Loop

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem prefixReg (s : State) (r : BitVec 5) (h9 : r ≠ 9) (h10 : r ≠ 10)
    (h11 : r ≠ 11) (h12 : r ≠ 12) : reg (prefixState s) r = reg s r := by
  change reg (((((s.writeReg64 (g 9) _).writeReg64 (g 10) _).writeReg64 (g 11) _).writeReg64 (g 10) _).writeReg64 (g 12) _) r = _
  rw [read_writeOther h12, read_writeOther h10, read_writeOther h11, read_writeOther h10, read_writeOther h9]

theorem prefixCount (s : State) : reg (prefixState s) 9 = actionCount s := by
  change reg (((((s.writeReg64 (g 9) _).writeReg64 (g 10) _).writeReg64 (g 11) _).writeReg64 (g 10) _).writeReg64 (g 12) _) 9 = _
  simp (disch := decide) only [read_writeOther, read_writeSame]

theorem prefixOffset (s : State) : reg (prefixState s) 11 = insertion s := by
  change reg ((((s.writeReg64 (g 9) _).writeReg64 (g 10) _).writeReg64 (g 11) _)
    |>.writeReg64 (g 10) _ |>.writeReg64 (g 12) _) 11 = _
  simp (disch := decide) only [read_writeOther, read_writeSame]

theorem prefixRequested (s : State) : reg (prefixState s) 12 = requested s := by
  exact read_writeSame (by decide : (12 : BitVec 5) ≠ 31)

theorem prefixFrame (s : State) : preserved s (prefixState s) := by
  constructor
  · rfl
  · intro i h0 outside
    have h9 : i ≠ 9 := by bv_omega
    have h10 : i ≠ 10 := by bv_omega
    have h11 : i ≠ 11 := by bv_omega
    have h12 : i ≠ 12 := by bv_omega
    change (((((s.writeReg64 (g 9) _).writeReg64 (g 10) _).writeReg64 (g 11) _).writeReg64 (g 10) _).writeReg64 (g 12) _).regs.read i = _
    rw [readGprOther h12, readGprOther h10, readGprOther h11, readGprOther h10, readGprOther h9]

theorem frameTrans {a b c : State} (ab : preserved a b) (bc : preserved b c) : preserved a c := by
  constructor
  · have eq := congrArg (fun s : State => {s with regs := a.regs, pc := a.pc, pstate := a.pstate, mem := a.mem}) bc.1
    exact eq.trans ab.1
  · intro i h0 h
    exact (bc.2 i h0 h).trans (ab.2 i h0 h)

theorem insertWord (s : State) : insertion s = BitVec.ofNat 64 (24 + (actionCount s).toNat) := by
  rw [BitVec.ofNat_add]
  simp [insertion, BitVec.ofNat_toNat, BitVec.add_comm]

theorem cursor (s : State) : reg s 0 + insertion s =
    address (reg s 0) (24 + (actionCount s).toNat) := by
  rw [insertWord]
  rfl

theorem requestedWord (s : State) : BitVec.ofNat 64 (requested s).toNat = requested s := by
  simp [BitVec.ofNat_toNat]

theorem storeApart {p : Profile} {k : Registered.Public}
    (geometry : Geometry p imageArm k) {n : Nat} (bound : n + 8 ≤ k.extent) :
    ∀ i < 8, ∀ j < imageArm.length, address (address k.actions n) i ≠ address k.entry j := by
  intro i hi j hj
  rw [address_assoc]
  exact addressesApart geometry.listValid geometry.codeValid geometry.listCode (by change n + i < k.extent; omega) hj

theorem returnApart {p : Profile} {k : Registered.Public}
    (geometry : Geometry p imageArm k) :
    ∀ i < 8, ∀ j < imageArm.length, address k.output i ≠ address k.entry j :=
  fun _ hi _ hj => addressesApart geometry.resultValid geometry.codeValid geometry.resultCode hi hj

def payloadWords (k : Registered.Public) : Nat := (k.requested - 16) / 8

theorem payloadLength {p : Profile} {k : Registered.Public} {image : List UInt8}
    (geometry : Geometry p image k) : 8 * payloadWords k = k.requested - 16 := by
  have min : 16 ≤ k.requested := geometry.admitted.2.2.1
  have al : k.requested % 8 = 0 := geometry.admitted.2.2.2
  unfold payloadWords
  omega

def headTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 7 k.request, ordinary k.entry 8,
   writeAt k.entry 9 (address k.actions k.actionOffset),
   writeAt k.entry 10 (address k.actions (k.actionOffset + 8)),
   ordinary k.entry 11, ordinary k.entry 12, ordinary k.entry 13, ordinary k.entry 14]

def currentKind (s : Input) : Address := s.cpu.mem.read64 (s.cpu.readReg64 .x1)

structure Prepared {os : OS} (l : Load os.profile) (s : Input) (t : State) : Prop where
  ready : Ready l.actualEntry t
  pc : t.pc = site l.actualEntry (if payloadWords (key (os := os) l s) = 0 then 19 else 15)
  frame : preserved s.cpu t
  actions : reg t 0 = reg s.cpu 0
  output : reg t 2 = reg s.cpu 2
  resultCount : reg t 9 = BitVec.ofNat 64 ((key (os := os) l s).count + (key (os := os) l s).requested)
  resultOffset : reg t 11 = BitVec.ofNat 64 (key (os := os) l s).actionOffset
  loopCount : reg t 12 = BitVec.ofNat 64 (8 * payloadWords (key (os := os) l s))
  payloadPtr : reg t 14 = address (reg s.cpu 0) ((key (os := os) l s).actionOffset + 16)
  bytes : t.mem.read8 = withHeader s.cpu.mem.read8 (key (os := os) l s) (currentKind s)
  stores : WordStores s.cpu.mem t.mem
  permits : ∀ a w, t.mem.canWrite a w = s.cpu.mem.canWrite a w
  cells : ∀ a, ¬ (key (os:=os) l s).list.Contains a → t.mem.cells a = s.cpu.mem.cells a

theorem prepare {os : OS} {l : Load os.profile} {input : Input} (h : Entry os l input)
    (fit : (key (os := os) l input).fits) :
    ∃ t, Walk l.actualEntry (continuation l) (headTrace (key (os := os) l input))
      (place l.actualEntry 7 (prefixState input.cpu)) t ∧ Prepared l input t := by
  let k := key (os := os) l input
  let s := input.cpu
  let b := l.actualEntry
  let addr := address k.actions k.actionOffset
  let count := actionCount s + requested s
  let payload := address addr 16
  let left := requested s - 16
  let dest := if payloadWords k = 0 then 19 else 15
  let s7 := place b 7 (prefixState s)
  let s8 := place b 8 (s7.writeReg64 (g 13) (currentKind input))
  let s9 := place b 9 (s8.writeReg64 (g 14) addr)
  let m1 := s.mem.write64 addr (requested s)
  let s10 := place b 10 (s9.setMem m1)
  let m2 := m1.write64 (address addr 8) (currentKind input)
  let s11 := place b 11 (s10.setMem m2)
  let s12 := place b 12 (s11.writeReg64 (g 9) count)
  let s13 := place b 13 (s12.writeReg64 (g 14) payload)
  let s14 := place b 14 ((s13.writeReg64 (g 12) left).setPState (flags (requested s) 16))
  let next := place b dest s14
  have sc := openScope h
  have bnd : k.actionOffset + k.requested ≤ k.extent := fit
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have keep0 : reg s7 0 = reg s 0 := prefixReg s 0 (by decide) (by decide) (by decide) (by decide)
  have keep1 : reg s7 1 = reg s 1 := prefixReg s 1 (by decide) (by decide) (by decide) (by decide)
  have off : reg s7 11 = insertion s := prefixOffset s
  have r7 : Ready b s7 := ⟨h.active, h.image⟩
  have p7 := stepLoad (i := ⟨7, by decide⟩) (dst := 13) (src := 1) (off := 0#64)
    rfl sc r7 rfl (by rw [keep1, BitVec.add_zero]; simpa only [address0] using h.requestReadable 0 8 (by decide))
  have p7' : Walk b (continuation l) [readAt b 7 k.request] s7 s8 := by
    simpa only [keep1, BitVec.add_zero] using p7
  have keep08 : reg s8 0 = reg s 0 := by
    simp (disch := decide) only [s8, regPlace, read_writeOther, keep0]
  have keep118 : reg s8 11 = insertion s := by
    simp (disch := decide) only [s8, regPlace, read_writeOther, off]
  have r8 : Ready b s8 := ⟨h.active, h.image⟩
  have p8 := stepPlus (i := ⟨8, by decide⟩) (d := 14) (a := 0) (b := 11) rfl sc r8 rfl
  have p8' : Walk b (continuation l) [ordinary b 8] s8 s9 := by
    rw [keep08, keep118, cursor] at p8
    exact p8
  have r9 : Ready b s9 := ⟨h.active, h.image⟩
  have addr9 : reg s9 14 = addr := read_writeSame (by decide : (14 : BitVec 5) ≠ 31)
  have sz9 : s9.readReg64 (g 12) = requested s := by
    change reg s9 12 = requested s
    simp (disch := decide) only [s9, s8, s7, regPlace, read_writeOther, prefixRequested]
  have p9 := stepStore (i := ⟨9, by decide⟩) (dst := 14) (src := g 12) (off := 0#64)
    rfl sc r9 rfl (by rw [addr9, BitVec.add_zero]; exact h.listWritable _ 8 (by change _ + 8 ≤ k.extent; omega))
  have p9' : Walk b (continuation l) [writeAt b 9 addr] s9 s10 := by
    simpa only [addr9, BitVec.add_zero, sz9] using p9
  have r10 : Ready b s10 := ⟨h.active, preserveImage64 h.image (storeApart h.geometry (n := k.actionOffset) (by change _ ≤ k.extent; omega)) _⟩
  have addr10 : reg s10 14 = addr := addr9
  have kind10 : s10.readReg64 (g 13) = currentKind input := by
    change reg s10 13 = currentKind input
    change reg (s8.writeReg64 (g 14) addr) 13 = _
    simp (disch := decide) only [s8, regPlace, read_writeOther, read_writeSame]
  have p10 := stepStore (i := ⟨10, by decide⟩) (dst := 14) (src := g 13) (off := 8#64)
    rfl sc r10 rfl (by
      rw [addr10, show addr + 8#64 = address k.actions (k.actionOffset+8) by exact address_assoc _ _ _]
      rw [show s10.mem = m1 from rfl, canWrite64]
      exact h.listWritable _ 8 (by change _ + 8 ≤ k.extent; omega))
  have p10' : Walk b (continuation l) [writeAt b 10 (address k.actions (k.actionOffset + 8))] s10 s11 := by
    rw [addr10, kind10, show addr + 8#64 = address k.actions (k.actionOffset+8) by exact address_assoc _ _ _] at p10
    have eq : address k.actions (k.actionOffset+8) = address addr 8 := (address_assoc _ _ _).symm
    simpa only [eq] using p10
  have r11 : Ready b s11 := ⟨h.active, preserveImage64 r10.image
    (by rw [show address addr 8 = address k.actions (k.actionOffset + 8) from address_assoc _ _ _]
        exact storeApart h.geometry (n := k.actionOffset + 8) (by change _ ≤ k.extent; omega)) _⟩
  have oldCount : reg s11 9 = actionCount s := by
    change reg (s8.writeReg64 (g 14) addr) 9 = _
    simp (disch := decide) only [s8, s7, regPlace, read_writeOther, prefixCount]
  have oldSize : reg s11 12 = requested s := sz9
  have p11 := stepPlus (i := ⟨11, by decide⟩) (d := 9) (a := 9) (b := 12) rfl sc r11 rfl
  have p11' : Walk b (continuation l) [ordinary b 11] s11 s12 := by
    simpa only [oldCount, oldSize] using p11
  have r12 : Ready b s12 := ⟨h.active, r11.image⟩
  have addr12 : reg s12 14 = addr := by
    change reg (s11.writeReg64 (g 9) count) 14 = _
    rw [read_writeOther (by decide : (14 : BitVec 5) ≠ 9)]
    exact addr9
  have p12 := stepBump (i := ⟨12, by decide⟩) (d := 14) (a := 14) (b := 16) rfl sc r12 rfl
  have p12' : Walk b (continuation l) [ordinary b 12] s12 s13 := by
    rw [addr12] at p12
    exact p12
  have r13 : Ready b s13 := ⟨h.active, r11.image⟩
  have size13 : reg s13 12 = requested s := by
    simp (disch := decide) only [s13, s12, regPlace, read_writeOther, oldSize]
  have p13 := stepReduce (i := ⟨13, by decide⟩) (r := 12) (b := 16) rfl sc r13 rfl
  have p13' : Walk b (continuation l) [ordinary b 13] s13 s14 := by
    rw [size13] at p13
    exact p13
  have r14 : Ready b s14 := ⟨h.active, r11.image⟩
  have plen : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  have zero : (flags (requested s) 16).z = decide (payloadWords k = 0) := by
    rw [zeroFlag]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro eq
      have requested16 : k.requested = 16 := congrArg BitVec.toNat eq
      omega
    · intro eq
      apply BitVec.eq_of_toNat_eq
      change k.requested = 16
      omega
  have p14 := stepCond (i := ⟨14, by decide⟩) (cond := .EQ) (off := 20) dest
    rfl sc r14 (s := s14) rfl (by
      have z : s14.pstate.z = decide (payloadWords k = 0) := zero
      by_cases eq : payloadWords k = 0
      · simp [ConditionHolds, z, dest, eq, show s14.pc = site b 14 from rfl, site, address, BitVec.add_assoc]
        rfl
      · simp [ConditionHolds, z, dest, eq])
  refine ⟨next, p7'.append (p8'.append (p9'.append (p10'.append
    (p11'.append (p12'.append (p13'.append p14)))))), ?_⟩
  have frame : preserved (prefixState s) next := by
    constructor
    · rfl
    · intro i hn outside
      have different (j : BitVec 5) (lo : 9 ≤ j.toNat) (hi : j.toNat ≤ 14) : i ≠ j := by
        intro eq
        subst i
        omega
      change ((((s8.writeReg64 (g 14) addr).writeReg64 (g 9) count).writeReg64 (g 14) payload).writeReg64 (g 12) left).regs.read i = _
      rw [readGprOther (different 12 (by decide) (by decide)),
        readGprOther (different 14 (by decide) (by decide)),
        readGprOther (different 9 (by decide) (by decide)),
        readGprOther (different 14 (by decide) (by decide))]
      change (s7.writeReg64 (g 13) (currentKind input)).regs.read i = _
      rw [readGprOther (different 13 (by decide) (by decide))]
      rfl
  have wb0 : (Region.mk addr 8).Valid := (subRegion h.geometry.listValid (by change _ ≤ k.extent; omega) (by decide)).1
  have wb1 : (Region.mk (address addr 8) 8).Valid := by
    rw [address_assoc]
    exact (subRegion h.geometry.listValid (by change _ ≤ k.extent; omega) (by decide)).1
  refine ⟨readyPlace r14, rfl, frameTrans (prefixFrame s) frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change reg next 0 = reg s 0
    -- The output status register has not yet been used.
    change reg (((((s7.writeReg64 (g 13) _).writeReg64 (g 14) _).writeReg64 (g 9) _).writeReg64 (g 14) _).writeReg64 (g 12) _) 0 = _
    simp (disch := decide) only [read_writeOther, keep0]
  · exact (frameTrans (prefixFrame s) frame).2 2 (by decide) (by decide)
  · change reg ((((s8.writeReg64 (g 14) _).writeReg64 (g 9) _).writeReg64 (g 14) _).writeReg64 (g 12) _) 9 = _
    simp (disch := decide) only [read_writeOther, read_writeSame]
    change actionCount s + requested s = BitVec.ofNat 64 ((actionCount s).toNat + (requested s).toNat)
    simp [BitVec.ofNat_add, BitVec.ofNat_toNat]
  · change reg ((((s8.writeReg64 (g 14) addr).writeReg64 (g 9) count).writeReg64 (g 14) payload).writeReg64 (g 12) left) 11 = _
    simp (disch := decide) only [read_writeOther, keep118]
    exact insertWord s
  · have bv : requested s - 16#64 = BitVec.ofNat 64 (k.requested - 16) := by
      apply BitVec.eq_of_toNat_eq
      have ge : (16#64) ≤ requested s := min
      rw [BitVec.toNat_sub_of_le ge]
      have req : k.requested < 2^64 := (requested s).isLt
      change k.requested - 16 = (BitVec.ofNat 64 (k.requested - 16)).toNat
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.requested - 16 < 2^64)]
    change reg ((s13.writeReg64 (g 12) left)) 12 = _
    rw [read_writeSame (by decide : (12 : BitVec 5) ≠ 31), show left = _ from bv, plen]
  · change reg ((s12.writeReg64 (g 14) payload).writeReg64 (g 12) left) 14 = _
    rw [read_writeOther (by decide : (14 : BitVec 5) ≠ 12), read_writeSame (by decide : (14 : BitVec 5) ≠ 31)]
    exact address_assoc _ _ _
  · change m2.read8 = _
    rw [show m2 = m1.write64 (address addr 8) (currentKind input) from rfl, byteWrite64 _ _ _ wb1,
      show m1 = s.mem.write64 addr (requested s) from rfl, byteWrite64 _ _ _ wb0, address_assoc]
    rw [← requestedWord s]
    rfl
  · exact (WordStores.write s.mem addr (requested s)).trans (.write m1 (address addr 8) (currentKind input))
  · intro a w
    change m2.canWrite a w = s.mem.canWrite a w
    simp [m2, m1]
  · intro a away
    have out : ∀ i < 16, a ≠ address addr i := by
      intro i hi eq
      unfold addr at eq
      rw [address_assoc] at eq
      apply away
      rw [eq]
      exact addressIn h.geometry.listValid (i:=k.actionOffset+i) (by change _ < k.extent;omega)
    change m2.cells a = s.mem.cells a
    refine (cellsOther m1 (address addr 8) _ a ?_).trans
      (cellsOther s.mem addr _ a (fun i hi => out i (by omega)))
    intro i hi
    rw [address_assoc]
    exact out _ (by omega)

end Quic.Action.ARM64
