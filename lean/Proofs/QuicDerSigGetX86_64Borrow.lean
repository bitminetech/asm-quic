import Proofs.QuicDerSigGetX86_64Integer

set_option maxRecDepth 10000

namespace Quic.DerSigGet.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.DerIntGet (address region add_toNat callReturn)
open Quic.Put24.Contract (Load)

private theorem containedAt {b a : Address} {offset size limit : Nat}
    (valid : (region b limit).Valid) (fits : offset + size ≤ limit) (nonempty : 0 < size)
    (h : (region (address b offset) size).Contains a) : (region b limit).Contains a := by
  have base := add_toNat b valid (by omega : offset < limit)
  change (address b offset).toNat ≤ a.toNat ∧ a.toNat < (address b offset).toNat + size at h
  change b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + limit
  omega

private theorem validAt {b : Address} {offset size limit : Nat}
    (valid : (region b limit).Valid) (fits : offset + size ≤ limit) (nonempty : 0 < size) :
    (region (address b offset) size).Valid := by
  have base := add_toNat b valid (by omega : offset < limit)
  change b.toNat + limit ≤ 2^64 at valid
  change (address b offset).toNat + size ≤ 2^64
  omega

private theorem alignedAt {b : Address} {delta : Nat} (h : b.toNat % 8 = 0)
    (d : delta % 8 = 0) : (address b delta).toNat % 8 = 0 := by
  rw [address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), h, d]

theorem frameBaseAligned {sp : Address} (aligned : sp.toNat % 16 = 8) :
    (sp - 80).toNat % 16 = 8 := by
  change (sp - 80#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  change (2^64 - 80 + sp.toNat) % 16 = _
  rw [Nat.add_mod, aligned]

def integerPublic (p : Public) (continuation : Address) (start scalarOffset : Nat) :
    Quic.DerIntGet.Public :=
  let frame := p.sp - 80
  ⟨p.integerEntry, p.input, address frame 8, address frame 40,
    address p.signature scalarOffset, frame, continuation, p.count, start, 8, 32, p.bytes⟩

theorem integerGeometry {os : OS} {p : Public} {e : Extents} {ret : Address}
    {start slot resume : Nat} (g : Geometry os.profile 210 215 p e)
    (stackAligned : p.sp.toNat % 16 = 8) (enough : 64 ≤ p.signatureCapacity)
    (offset : slot = 0 ∨ slot = 32)
    (returnOffset : resume = 126 ∨ resume = 168) (returned : ret = address p.entry resume) :
    Quic.DerIntGet.Geometry os.profile 215 (integerPublic p ret start slot) ⟨e.input, 8, 32⟩ := by
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have returnWidth : Quic.DerIntGet.returnWidth os.profile = 1 := by cases os <;> rfl
  let f : Address := p.sp - 80
  let next := region (address f 40) 8
  let bounds := region (address f 8) 32
  let mag := region (address p.signature slot) 32
  let code := region p.entry 210
  let integer := region p.integerEntry 215
  let src := region p.input e.input
  let output := region p.signature e.signature
  let stack := region f 88
  have stackEq : p.stack os.profile = stack := by simp [Public.stack, stackSize, stack, f]
  have stackValid : stack.Valid := stackEq ▸ g.valid _ (by simp)
  have outputValid : output.Valid := g.valid _ (by simp [output])
  have wrapperValid : code.Valid := g.valid _ (by simp [code])
  have slotFits : slot + 32 ≤ e.signature := by
    have cap := g.declared.2.2
    rcases offset with rfl | rfl <;> omega
  have retFits : resume + 1 ≤ 210 := by rcases returnOffset with rfl | rfl <;> decide
  have nextIn : ∀ a, next.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have boundsIn : ∀ a, bounds.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have magIn : ∀ a, mag.Contains a → output.Contains a :=
    fun _ => containedAt outputValid slotFits (by decide)
  have retIn : ∀ a, (region ret 1).Contains a → code.Contains a := by
    rw [returned]
    exact fun _ => containedAt wrapperValid retFits (by decide)
  have stackOutput : stack.Disjoint output := by
    intro a hstack hout
    exact g.writableDisjoint.2.2 a hout (stackEq.symm ▸ hstack)
  have stackApart {b : Region} (hb : b ∈ [src, p.boundsRegion, code, integer,
      region p.continuation (Quic.DerIntGet.returnWidth os.profile)]) : stack.Disjoint b := by
    rw [← stackEq]
    exact g.exclusive _ (by simp) _ hb
  have sigApart {b : Region} (hb : b ∈ [src, p.boundsRegion, code, integer,
      region p.continuation (Quic.DerIntGet.returnWidth os.profile)]) : output.Disjoint b :=
    g.exclusive _ (by simp [output]) _ hb
  have inputAligned := g.aligned p.input (by simp)
  have magAligned := g.aligned p.signature (by simp)
  have baseAligned : f.toNat % 8 = 0 := by
    have h := frameBaseAligned stackAligned
    change f.toNat % 16 = 8 at h
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), h]
  have inValid : src.Valid := g.valid _ (by simp [src])
  have leafValid : integer.Valid := g.valid _ (by simp [integer])
  have nextValid : next.Valid := validAt stackValid (by decide) (by decide)
  have magValid : mag.Valid := validAt outputValid slotFits (by decide)
  have boundsValid : bounds.Valid := validAt stackValid (by decide) (by decide)
  refine ⟨g.declared.1, Nat.le_refl 8, Nat.le_refl 32, g.captured, inValid,
    nextValid, magValid, boundsValid, ?_, leafValid, ?_, ?_, ?_, ?_, ?_⟩
  · change (region f os.profile.stack).Valid
    rw [stackSize]
    exact Quic.DerIntGet.valid_mono (by decide : 8 ≤ 88) stackValid
  · rw [returnWidth, returned]
    exact validAt wrapperValid retFits (by decide)
  · intro a ha
    change a ∈ [p.input,address f 8,address f 40,address p.signature slot] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact inputAligned
    · exact alignedAt baseAligned (by decide)
    · exact alignedAt baseAligned (by decide)
    · apply alignedAt magAligned
      rcases offset with rfl | rfl <;> decide
  · intro r hr b hb a ha hb'
    change r ∈ [next, mag] at hr
    change b ∈ [src,bounds,region f os.profile.stack,integer,
      region ret (Quic.DerIntGet.returnWidth os.profile)] at hb
    rw [stackSize, returnWidth] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hb
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact stackApart (by simp) a (nextIn a ha) hb'
    · have x := (add_toNat f stackValid (by decide : 40 < 88))
      have y := (add_toNat f stackValid (by decide : 8 < 88))
      change (address f 40).toNat ≤ a.toNat ∧ a.toNat < (address f 40).toNat + 8 at ha
      change (address f 8).toNat ≤ a.toNat ∧ a.toNat < (address f 8).toNat + 32 at hb'
      omega
    · have x := (add_toNat f stackValid (by decide : 40 < 88))
      change (address f 40).toNat ≤ a.toNat ∧ a.toNat < (address f 40).toNat + 8 at ha
      change f.toNat ≤ a.toNat ∧ a.toNat < f.toNat + 8 at hb'
      omega
    · exact stackApart (by simp) a (nextIn a ha) hb'
    · exact stackApart (by simp) a (nextIn a ha) (retIn a hb')
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact stackOutput a (boundsIn a hb') (magIn a ha)
    · exact stackOutput a ((Quic.DerIntGet.contains_mono (by decide : 8 ≤ 88)) hb') (magIn a ha)
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact sigApart (by simp) a (magIn a ha) (retIn a hb')
  · exact fun a hn hm => stackOutput a (nextIn a hn) (magIn a hm)
  · intro h
    apply g.separateCode ret _ h
    rw [returned]
    exact Quic.DerIntGet.contains_of_index _ wrapperValid (by omega)

open Quic.DerIntGet.X86_64 (ByteFrame)

def LocalWrites (p : Public) (e : Extents) (a : Address) : Prop :=
  p.stackWritable.Contains a ∨ (region p.signature e.signature).Contains a

structure Prepared (p : Public) (s : Cpu) (start slot : Nat) : Prop where
  input : s.regs.rdi = p.input
  stack : s.regs.rsp = p.sp - 80
  bounds : s.regs.rsi = address s.regs.rsp 8
  next : s.regs.rdx = address s.regs.rsp 40
  magnitude : s.regs.rcx = address p.signature slot
  count : (s.mem.readSize .q (address s.regs.rsp 8)).toNat = p.count
  offset : (s.mem.readSize .q (address s.regs.rsp 16)).toNat = start
  nextCapacity : (s.mem.readSize .q (address s.regs.rsp 24)).toNat = 8
  magnitudeCapacity : (s.mem.readSize .q (address s.regs.rsp 32)).toNat = 32

theorem callerFrameOutside {os : OS} {p : Public} {e : Extents}
    (g : Geometry os.profile 210 215 p e) {b : Region}
    (hb : b = region p.input e.input ∨ b = region p.entry 210 ∨
      b = region p.integerEntry 215) {a : Address} (ha : b.Contains a) :
    ¬ LocalWrites p e a := by
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have incl : p.stackWritable.Contains a → (p.stack os.profile).Contains a := by
    simp only [Public.stack, Public.stackWritable, stackSize]
    exact Quic.DerIntGet.contains_mono (by decide : 80 ≤ 88)
  have borrow : b ∈ [region p.input e.input, p.boundsRegion, region p.entry 210,
      region p.integerEntry 215, region p.continuation (Quic.DerIntGet.returnWidth os.profile)] := by
    rcases hb with rfl | rfl | rfl <;> simp
  intro hw
  exact hw.elim (fun h => g.exclusive _ (by simp) b borrow a (incl h) ha)
    (fun h => g.exclusive _ (by simp) b borrow a h ha)

theorem wrapperImageOfFrame {os : OS} {l : Load os.profile} {g : Invocation} {m : Mem}
    (loaded : Loaded os l g)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem m) :
    HasImage l.actualEntry m := by
  let p := key (os := os) l g.cpu
  have valid : (region p.entry imageX86_64.length).Valid := loaded.geometry.valid _ (by simp [p])
  intro j hj
  rw [← loaded.image j hj]
  exact frame _ (callerFrameOutside loaded.geometry (Or.inr (Or.inl rfl))
    (Quic.DerIntGet.contains_of_index p.entry valid hj))

theorem preparedKey {os : OS} {l inner : Load os.profile} {g : Invocation} {s : Cpu}
    {site start slot : Nat} (loaded : Loaded os l g) (linked : Nested l inner site)
    (setup : Prepared (key (os := os) l g.cpu) s start slot)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    Quic.DerIntGet.X86_64.key (os := os) inner s =
      integerPublic (key (os := os) l g.cpu) (callReturn inner) start slot := by
  let p := key (os := os) l g.cpu
  have geom : Geometry os.profile 210 215 p g.extents := loaded.geometry
  have rangeInput : (region p.input g.extents.input).Valid := geom.valid _ (by simp)
  have apart (j : Nat) (hj : j < g.extents.input) : ¬ LocalWrites p g.extents (address p.input j) :=
    callerFrameOutside geom (Or.inl rfl) (Quic.DerIntGet.contains_of_index _ rangeInput hj)
  have bytes : Quic.DerIntGet.slice s.mem.read p.input p.count = p.bytes := by
    unfold Quic.DerIntGet.slice
    change ((List.range p.count).map _) = ((List.range p.count).map _)
    apply List.map_congr_left
    intro j hj
    rw [frame _ (apart j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) geom.declared.1))]
    rfl
  unfold Quic.DerIntGet.X86_64.key integerPublic
  simp only [setup.input, setup.bounds, setup.next, setup.magnitude,
    Quic.DerIntGet.address_add, Nat.reduceAdd, linked.2.2.2.1]
  rw [setup.count, setup.offset, setup.nextCapacity, setup.magnitudeCapacity, setup.stack]
  have same : Quic.DerIntGet.slice s.mem.read (key (os := os) l g.cpu).input
      (key (os := os) l g.cpu).count = p.bytes := bytes
  rw [same]
  rfl

theorem loadPreparedInteger {os : OS} {l inner : Load os.profile} {g : Invocation} {s : Cpu}
    {site start slot : Nat} (loaded : Loaded os l g) (linked : Nested l inner site)
    (identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile)
    (which : site = 121 ∨ site = 163) (offset : slot = 0 ∨ slot = 32)
    (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (setup : Prepared (key (os := os) l g.cpu) s start slot)
    (pc : s.rip = inner.actualEntry) (link : s.mem.readSize .q s.regs.rsp = callReturn inner)
    (live : s.ms = none)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    Quic.DerIntGet.X86_64.Loaded os inner (integerGuest g s) := by
  let p := key (os := os) l g.cpu
  let f := p.sp - 80
  have geom : Geometry os.profile 210 215 p g.extents := loaded.geometry
  have width : os.profile.callLength = 5 := by cases os <;> rfl
  have ret : callReturn inner = address p.entry (site+5) := by
    rw [callReturn, linked.2.2.2.2, width, Quic.DerIntGet.address_add]
    rfl
  have siteBound : site+5 = 126 ∨ site+5 = 168 := by rcases which with rfl | rfl <;> decide
  have retBound : site+5 < 210 := by omega
  have rangeCode : (region p.integerEntry 215).Valid := geom.valid _ (by simp)
  have rangeWrapper : (region p.entry 210).Valid := geom.valid _ (by simp)
  have rangeInput : (region p.input g.extents.input).Valid := geom.valid _ (by simp)
  have enoughExt : 64 ≤ g.extents.signature := Nat.le_trans enough geom.declared.2.2
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have stackValid : (region f 88).Valid := by
    simpa [Public.stack, f, stackSize] using geom.valid (p.stack os.profile) (by simp)
  have writableValid : p.stackWritable.Valid := Quic.DerIntGet.valid_mono (by decide : 80 ≤ 88) stackValid
  have signatureValid : (region p.signature g.extents.signature).Valid := geom.valid _ (by simp)
  have inputGrant (j : Nat) (hj : j < g.extents.input) :
      g.readable (address s.regs.rdi j) ∧ canonical (address s.regs.rdi j) = true := by
    rw [setup.input]
    exact loaded.readable _ (Or.inl (Quic.DerIntGet.contains_of_index _ rangeInput hj))
  have stackGrant (j : Nat) (hj : j < 88) :
      g.readable (address f j) ∧ canonical (address f j) = true := by
    apply loaded.readable _ (Or.inr (Or.inr ?_))
    simpa [Public.stack, stackSize, f] using Quic.DerIntGet.contains_of_index _ stackValid hj
  have boundsGrant (j : Nat) (hj : j < 32) :
      g.readable (address s.regs.rsi j) ∧ canonical (address s.regs.rsi j) = true := by
    rw [setup.bounds, setup.stack, Quic.DerIntGet.address_add]
    exact stackGrant _ (by omega)
  have nextGrant (j : Nat) (hj : j < 8) :
      g.writable (address s.regs.rdx j) ∧ canonical (address s.regs.rdx j) = true := by
    rw [setup.next, setup.stack, Quic.DerIntGet.address_add]
    exact loaded.writable _ (Or.inr (Or.inr
      (Quic.DerIntGet.contains_of_index _ writableValid (show 40+j < 80 by omega))))
  have scalarGrant (j : Nat) (hj : j < 32) :
      g.writable (address s.regs.rcx j) ∧ canonical (address s.regs.rcx j) = true := by
    rw [setup.magnitude, Quic.DerIntGet.address_add]
    apply loaded.writable _ (Or.inr (Or.inl (Quic.DerIntGet.contains_of_index _ signatureValid ?_)))
    rcases offset with rfl | rfl <;> omega
  have codeGrant (j : Nat) (hj : j < 215) :
      g.executable (address inner.actualEntry j) ∧ canonical (address inner.actualEntry j) = true := by
    rw [linked.2.2.2.1]
    exact loaded.executable _ (Or.inr (Quic.DerIntGet.contains_of_index _ rangeCode hj))
  have returnGrant : g.executable (callReturn inner) ∧ canonical (callReturn inner) = true := by
    rw [ret]
    exact loaded.executable _ (Or.inl (Quic.DerIntGet.contains_of_index _ rangeWrapper retBound))
  refine ⟨identity, ?_, pc, live, ?_, ?_, link, returnGrant.2, fun j hj => (inputGrant j hj).1,
    fun j hj => (boundsGrant j hj).1, fun j hj => (nextGrant j hj).1, fun j hj => (scalarGrant j hj).1,
    ?_, fun j hj => (codeGrant j hj).1, returnGrant.1, ?_⟩
  · change Quic.DerIntGet.Geometry os.profile 215 (Quic.DerIntGet.X86_64.key inner s) _
    rw [preparedKey loaded linked setup frame]
    exact integerGeometry geom loaded.stackAligned enough offset siteBound ret
  · rw [linked.2.2.2.1]
    intro j hj
    rw [← loaded.integerImage j hj]
    exact frame _ (callerFrameOutside geom (Or.inr (Or.inr rfl))
      (Quic.DerIntGet.contains_of_index _ rangeCode hj))
  · rw [show (integerGuest g s).cpu.regs.rsp = p.sp - 80 from setup.stack]
    exact frameBaseAligned loaded.stackAligned
  · intro j hj
    change g.readable (address s.regs.rsp j)
    rw [setup.stack]
    exact (stackGrant j (by omega)).1
  · refine ⟨fun j hj => (inputGrant j hj).2, fun j hj => (boundsGrant j hj).2,
      fun j hj => (nextGrant j hj).2, fun j hj => (scalarGrant j hj).2, ?_,
      fun j hj => (codeGrant j hj).2⟩
    intro j hj
    change canonical (address s.regs.rsp j) = true
    rw [setup.stack]
    exact (stackGrant j (by omega)).2

end Quic.DerSigGet.X86_64
