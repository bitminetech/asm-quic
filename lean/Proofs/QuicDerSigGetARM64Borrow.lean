import Proofs.QuicDerSigGetARM64Call

set_option maxRecDepth 10000

namespace Quic.DerSigGet.ARM64

open Arm64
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

theorem frameBaseAligned {sp : Address} (aligned : sp.toNat % 16 = 0) :
    (sp - 80).toNat % 16 = 0 := by
  change (sp - 80#64).toNat % 16 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  change (2^64 - 80 + sp.toNat) % 16 = _
  rw [Nat.add_mod, aligned]

def integerPublic (p : Public) (continuation : Address) (start scalarOffset : Nat) :
    Quic.DerIntGet.Public :=
  let frame := p.sp - 80
  ⟨p.integerEntry, p.input, address frame 16, address frame 48,
    address p.signature scalarOffset, frame, continuation, p.count, start, 8, 32, p.bytes⟩

theorem integerGeometry {os : OS} {p : Public} {e : Extents} {ret : Address}
    {start slot resume : Nat} (g : Geometry os.profile 212 256 p e)
    (stackAligned : p.sp.toNat % 16 = 0) (enough : 64 ≤ p.signatureCapacity)
    (offset : slot = 0 ∨ slot = 32)
    (returnOffset : resume = 120 ∨ resume = 156) (returned : ret = address p.entry resume) :
    Quic.DerIntGet.Geometry os.profile 256 (integerPublic p ret start slot) ⟨e.input, 8, 32⟩ := by
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have returnWidth : Quic.DerIntGet.returnWidth os.profile = 4 := by cases os <;> rfl
  let f : Address := p.sp - 80
  let next := region (address f 48) 8
  let bounds := region (address f 16) 32
  let mag := region (address p.signature slot) 32
  let code := region p.entry 212
  let integer := region p.integerEntry 256
  let src := region p.input e.input
  let output := region p.signature e.signature
  let stack := region f 80
  have stackEq : p.stack os.profile = stack := by simp [Public.stack, stackSize, stack, f]
  have stackValid : stack.Valid := stackEq ▸ g.valid _ (by simp)
  have outputValid : output.Valid := g.valid _ (by simp [output])
  have wrapperValid : code.Valid := g.valid _ (by simp [code])
  have slotFits : slot + 32 ≤ e.signature := by
    have cap := g.declared.2.2
    rcases offset with rfl | rfl <;> omega
  have retFits : resume + 4 ≤ 212 := by rcases returnOffset with rfl | rfl <;> decide
  have nextIn : ∀ a, next.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have boundsIn : ∀ a, bounds.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have magIn : ∀ a, mag.Contains a → output.Contains a :=
    fun _ => containedAt outputValid slotFits (by decide)
  have retIn : ∀ a, (region ret 4).Contains a → code.Contains a := by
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
    change f.toNat % 16 = 0 at h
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
    change f.toNat + 0 ≤ 2^64
    exact Nat.le_of_lt (BitVec.isLt f)
  · rw [returnWidth, returned]
    exact validAt wrapperValid retFits (by decide)
  · intro a ha
    change a ∈ [p.input,address f 16,address f 48,address p.signature slot] at ha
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
    · have x := (add_toNat f stackValid (by decide : 48 < 80))
      have y := (add_toNat f stackValid (by decide : 16 < 80))
      change (address f 48).toNat ≤ a.toNat ∧ a.toNat < (address f 48).toNat + 8 at ha
      change (address f 16).toNat ≤ a.toNat ∧ a.toNat < (address f 16).toNat + 32 at hb'
      omega
    · exact Nat.not_lt_of_ge hb'.1 hb'.2
    · exact stackApart (by simp) a (nextIn a ha) hb'
    · exact stackApart (by simp) a (nextIn a ha) (retIn a hb')
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact stackOutput a (boundsIn a hb') (magIn a ha)
    · exact Nat.not_lt_of_ge hb'.1 hb'.2
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact sigApart (by simp) a (magIn a ha) (retIn a hb')
  · exact fun a hn hm => stackOutput a (nextIn a hn) (magIn a hm)
  · intro h
    apply g.separateCode ret _ h
    rw [returned]
    exact Quic.DerIntGet.contains_of_index _ wrapperValid (by omega)

open Quic.DerIntGet.ARM64 (ByteFrame)

def LocalWrites (p : Public) (e : Extents) (a : Address) : Prop :=
  p.stackWritable.Contains a ∨ (region p.signature e.signature).Contains a

structure Prepared (p : Public) (s : State) (start slot : Nat) : Prop where
  input : s.readReg64 .x0 = p.input
  stack : s.sp = p.sp - 80
  bounds : s.readReg64 .x1 = address s.sp 16
  next : s.readReg64 .x2 = address s.sp 48
  magnitude : s.readReg64 .x3 = address p.signature slot
  count : (s.mem.read64 (address s.sp 16)).toNat = p.count
  offset : (s.mem.read64 (address s.sp 24)).toNat = start
  nextCapacity : (s.mem.read64 (address s.sp 32)).toNat = 8
  magnitudeCapacity : (s.mem.read64 (address s.sp 40)).toNat = 32
  readable : ∀ j < 4, s.mem.canRead (address s.sp (16 + 8*j)) 8 = true

theorem callerFrameOutside {os : OS} {p : Public} {e : Extents}
    (g : Geometry os.profile 212 256 p e) {b : Region}
    (hb : b = region p.input e.input ∨ b = region p.entry 212 ∨
      b = region p.integerEntry 256) {a : Address} (ha : b.Contains a) :
    ¬ LocalWrites p e a := by
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = p.stackWritable := by
    simp [Public.stack, Public.stackWritable, stackSize]
  have borrow : b ∈ [region p.input e.input, p.boundsRegion, region p.entry 212,
      region p.integerEntry 256, region p.continuation (Quic.DerIntGet.returnWidth os.profile)] := by
    rcases hb with rfl | rfl | rfl <;> simp
  intro hw
  exact hw.elim (fun h => g.exclusive _ (by simp) b borrow a (stack.symm ▸ h) ha)
    (fun h => g.exclusive _ (by simp) b borrow a h ha)

theorem wrapperImageOfFrame {os : OS} {l : Load os.profile} {g : Invocation} {m : Memory}
    (loaded : Loaded os l g)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem m) :
    HasImage l.actualEntry m := by
  let p := key (os := os) l g.state
  have geom : Geometry os.profile 212 256 p g.extents := loaded.geometry
  have valid : (region p.entry 212).Valid := geom.valid _ (by simp)
  intro j
  obtain ⟨aligned, exec, word⟩ := loaded.image j
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, frame.1] using exec
  · rw [← word]
    apply Quic.DerIntGet.ARM64.agreeRead32
    intro k hk
    rw [Quic.DerIntGet.address_add]
    apply frame.2
    have inside : 4 * j.val + k < 212 := by
      have bound : j.val < 53 := j.isLt
      omega
    exact callerFrameOutside geom (Or.inr (Or.inl rfl))
      (Quic.DerIntGet.contains_of_index p.entry valid inside)

theorem preparedKey {os : OS} {l inner : Load os.profile} {g : Invocation} {s : State}
    {site start slot : Nat} (loaded : Loaded os l g) (linked : Nested l inner site)
    (setup : Prepared (key (os := os) l g.state) s start slot)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    Quic.DerIntGet.ARM64.key (os := os) inner s =
      integerPublic (key (os := os) l g.state) (callReturn inner) start slot := by
  let p := key (os := os) l g.state
  have geom : Geometry os.profile 212 256 p g.extents := loaded.geometry
  have rangeInput : (region p.input g.extents.input).Valid := geom.valid _ (by simp)
  have apart (j : Nat) (hj : j < g.extents.input) : ¬ LocalWrites p g.extents (address p.input j) :=
    callerFrameOutside geom (Or.inl rfl) (Quic.DerIntGet.contains_of_index _ rangeInput hj)
  have bytes : Quic.DerIntGet.slice s.mem.read8 p.input p.count = p.bytes := by
    unfold Quic.DerIntGet.slice
    change ((List.range p.count).map _) = ((List.range p.count).map _)
    apply List.map_congr_left
    intro j hj
    rw [frame.read8 (apart j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) geom.declared.1))]
    rfl
  unfold Quic.DerIntGet.ARM64.key integerPublic
  simp only [setup.input, setup.bounds, setup.next, setup.magnitude,
    Quic.DerIntGet.address_add, Nat.reduceAdd, linked.2.2.2.1]
  rw [setup.count, setup.offset, setup.nextCapacity, setup.magnitudeCapacity, setup.stack]
  have same : Quic.DerIntGet.slice s.mem.read8 (key (os := os) l g.state).input
      (key (os := os) l g.state).count = p.bytes := bytes
  rw [same]
  rfl

theorem loadPreparedInteger {os : OS} {l inner : Load os.profile} {g : Invocation} {s : State}
    {site start slot : Nat} (loaded : Loaded os l g) (linked : Nested l inner site)
    (identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile)
    (which : site = 116 ∨ site = 152) (offset : slot = 0 ∨ slot = 32)
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (setup : Prepared (key (os := os) l g.state) s start slot)
    (pc : s.pc = inner.actualEntry) (link : s.readReg64 .lr = callReturn inner)
    (live : s.status = .Running)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    Quic.DerIntGet.ARM64.Loaded os inner ⟨s, ⟨g.extents.input, 8, 32⟩⟩ := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  have geom : Geometry os.profile 212 256 p g.extents := loaded.geometry
  have width : os.profile.callLength = 4 := by cases os <;> rfl
  have ret : callReturn inner = address p.entry (site+4) := by
    rw [callReturn, linked.2.2.2.2, width, Quic.DerIntGet.address_add]
    rfl
  have siteBound : site+4 = 120 ∨ site+4 = 156 := by
    rcases which with rfl | rfl <;> decide
  have rangeCode : (region p.integerEntry 256).Valid := geom.valid _ (by simp)
  have rangeInput : (region p.input g.extents.input).Valid := geom.valid _ (by simp)
  have apart (j : Nat) (hj : j < g.extents.input) : ¬ LocalWrites p g.extents (address p.input j) :=
    callerFrameOutside geom (Or.inl rfl) (Quic.DerIntGet.contains_of_index _ rangeInput hj)
  have q := preparedKey loaded linked setup frame
  have wrapper := wrapperImageOfFrame loaded frame
  have indexBound : (site+4)/4 < words.length := by
    rcases which with rfl | rfl <;> decide
  have back : 4 * ((site+4)/4) = site+4 := by rcases which with rfl | rfl <;> decide
  have resume := wrapper ⟨(site+4)/4, indexBound⟩
  change (address p.entry (4*((site+4)/4))).toNat % 4 = 0 ∧
    s.mem.canExec (address p.entry (4*((site+4)/4))) 4 = true ∧ _ at resume
  rw [back, ← ret] at resume
  have enoughExt : 64 ≤ g.extents.signature := Nat.le_trans enough geom.declared.2.2
  refine ⟨identity, ?_, pc, live, ?_, ?_, ?_, ?_, ?_, ?_, link, resume.1, resume.2.1⟩
  · change Quic.DerIntGet.Geometry os.profile 256 (Quic.DerIntGet.ARM64.key inner s) _
    rw [q]
    exact integerGeometry geom loaded.stackAligned enough offset siteBound ret
  · rw [linked.2.2.2.1]
    apply Quic.DerIntGet.ARM64.image_of_agrees _ _ _ loaded.integerImage frame.1
    intro j hj
    exact frame.2 _ (callerFrameOutside geom (Or.inr (Or.inr rfl))
      (Quic.DerIntGet.contains_of_index _ rangeCode hj))
  · intro j hj
    change s.mem.canRead (address (s.readReg64 .x0) j) 1 = true
    rw [setup.input, frame.canRead (apart j hj)]
    exact loaded.inputReadable j hj
  · intro j hj
    change s.mem.canRead (address (s.readReg64 .x1) (8*j)) 8 = true
    rw [setup.bounds, Quic.DerIntGet.address_add]
    exact setup.readable j hj
  · intro _
    change s.mem.canWrite (s.readReg64 .x2) 8 = true
    rw [setup.next, setup.stack, frame.canWrite]
    exact (loaded.stackWord 6 (by decide)).2
  · intro j hj
    change j < 32 at hj
    change s.mem.canWrite (address (s.readReg64 .x3) j) 1 = true
    rw [setup.magnitude, Quic.DerIntGet.address_add, frame.canWrite]
    apply loaded.signatureWritable
    rcases offset with rfl | rfl <;> omega
  · change s.sp.toNat % 16 = 0
    rw [setup.stack]
    exact frameBaseAligned loaded.stackAligned

end Quic.DerSigGet.ARM64
