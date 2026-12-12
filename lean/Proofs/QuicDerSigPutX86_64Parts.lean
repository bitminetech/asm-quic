import Proofs.QuicDerSigPutX86_64Second

set_option maxHeartbeats 1000000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (address address_add address_nat contains_address contains_subregion region slice slice_ext)
open Quic.Put24.Contract (Load)
open Quic.DerIntPut.X86_64 (ByteFrame)

def PairBytes (os : OS) (p : Public) (before after : Mem) : Prop :=
  slice after.read (address p.dst 2) p.r.bytes =
      Quic.DerIntPut.reference (slice before.read p.src 32) ∧
  slice after.read (address p.dst (2 + p.r.bytes)) p.s.bytes =
      Quic.DerIntPut.reference (slice before.read (address p.src 32) 32) ∧
  ByteFrame (fun a => (region (address p.dst 2) (p.r.bytes + p.s.bytes)).Contains a ∨
    (p.stackWritable os.profile).Contains a) before after

private theorem innerInput {os : OS} {p : Public} {size : Nat} {initial callee : Mem}
    (geo : Geometry os.profile p size) (frame : ByteFrame (frameOf os p) initial callee)
    (off : Nat) (fit : off + 32 ≤ 64) :
    slice callee.read (address p.src off) 32 = slice initial.read (address p.src off) 32 := by
  apply slice_ext
  intro i hi
  apply frame
  rw [address_add]
  intro owns
  have inSource : p.source.Contains (address p.src (off+i)) :=
    contains_address geo.valuesValid.1 (by omega)
  exact owns.elim (fun h => (geometryValueSources geo).1 _ h inSource)
    (fun h => (geometryValueSources geo).2.2 _ (stackWritableInside h) inSource)

theorem middleStackFrame {os : OS} {l : Load os.profile} {g : Guest} {t v : Cpu}
    (entry : Loaded os l g)
    (mid : Middle l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) t v) :
    let p := key (os := os) l g
    ByteFrame (fun a => (p.stackWritable os.profile).Contains a) t.mem v.mem := by
  dsimp only
  let p := key (os := os) l g
  rw [mid.mem]
  apply ByteFrame.word
  intro i hi
  have full : (region (p.stackBase os.profile) 56).Valid := by cases os <;> exact entry.geometry.stackValid
  have small : (region (p.stackBase os.profile) 48).Valid := by
    have h := regionSub (offset := 0) (size := 48) full (by decide) (by decide)
    rwa [Quic.DerIntPut.address_zero] at h
  cases os <;> exact contains_address small (show i < 48 by omega)

theorem preSecondFrame {os : OS} {l a : Load os.profile} {g t : Guest} {u v : Cpu}
    (entry : Loaded os l g) (first : Called os l a g u t false)
    (mid : Middle l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) t.cpu v)
    (start : ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem u.mem) :
    ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem v.mem :=
  (start.trans (widenedFrame entry first)).trans (fun addr outside =>
    middleStackFrame entry mid addr (fun h => outside (.inr h)))

theorem secondCount {os : OS} {l b : Load os.profile} {g z : Guest} {v : Cpu}
    (entry : Loaded os l g) (second : Called os l b g v z true)
    (frame : ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem v.mem) :
    let p := key (os := os) l g
    z.cpu.mem.readSize .q (address (p.stackBase os.profile) 40) = BitVec.ofNat 64 p.s.bytes := by
  dsimp only
  let p := key (os := os) l g
  let q := integerKey os.profile p true 65
  have run := second.run
  rw [← second.sameKey] at run
  have h := (Quic.DerIntPut.X86_64.output os b (integerGuest g v) z _ second.loaded run).2.1
  change z.cpu.mem.readSize .q (Quic.DerIntPut.X86_64.key (os := os) b v).written =
    BitVec.ofNat 64 (Quic.DerIntPut.reference
      (slice v.mem.read (Quic.DerIntPut.X86_64.key (os := os) b v).src 32)).length at h
  rw [second.sameKey] at h
  change z.cpu.mem.readSize .q q.written = BitVec.ofNat 64
    (Quic.DerIntPut.reference (slice v.mem.read (address p.src 32) 32)).length at h
  rw [innerInput entry.geometry frame 32 (by decide),
    (scalar_size (Quic.DerIntPut.length_slice g.cpu.mem.read (address p.src 32) 32)).1] at h
  cases os <;> exact h

theorem pairBytes {os : OS} {l a b : Load os.profile} {g t z : Guest} {u v : Cpu}
    (entry : Loaded os l g) (first : Called os l a g u t false) (second : Called os l b g v z true)
    (startFrame : ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem u.mem)
    (startStack : ByteFrame (fun a => ((key (os := os) l g).stackWritable os.profile).Contains a) g.cpu.mem u.mem)
    (mid : Middle l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) t.cpu v) :
    PairBytes os (key (os := os) l g) g.cpu.mem z.cpu.mem := by
  let p := key (os := os) l g
  let s := g.cpu
  let q := integerKey os.profile p false 32
  let r := integerKey os.profile p true 65
  have rsize := (scalar_size (Quic.DerIntPut.length_slice s.mem.read p.src 32))
  have ssize := (scalar_size (Quic.DerIntPut.length_slice s.mem.read (address p.src 32) 32))
  obtain ⟨rlen, validR, capR⟩ := rsize
  obtain ⟨slen, validS, capS⟩ := ssize
  change 3 ≤ p.r.bytes at validR
  change p.r.bytes ≤ 35 at capR
  change 3 ≤ p.s.bytes at validS
  change p.s.bytes ≤ 35 at capS
  have writesOnlyStack := middleStackFrame entry mid
  have middleFrame := preSecondFrame entry first mid startFrame
  have sourceR := innerInput entry.geometry startFrame 0 (by decide)
  rw [Quic.DerIntPut.address_zero] at sourceR
  have sourceS := innerInput entry.geometry middleFrame 32 (by decide)
  have runR := first.run
  rw [← first.sameKey] at runR
  have runS := second.run
  rw [← second.sameKey] at runS
  obtain ⟨_, _, outR, outsideR, _⟩ := Quic.DerIntPut.X86_64.output os a (integerGuest g u) t _ first.loaded runR
  obtain ⟨_, _, outS, outsideS, _⟩ := Quic.DerIntPut.X86_64.output os b (integerGuest g v) z _ second.loaded runS
  change slice t.cpu.mem.read (Quic.DerIntPut.X86_64.key (os := os) a u).dst
      (Quic.DerIntPut.reference (slice u.mem.read (Quic.DerIntPut.X86_64.key (os := os) a u).src 32)).length =
    Quic.DerIntPut.reference (slice u.mem.read (Quic.DerIntPut.X86_64.key (os := os) a u).src 32) at outR
  change slice z.cpu.mem.read (Quic.DerIntPut.X86_64.key (os := os) b v).dst
      (Quic.DerIntPut.reference (slice v.mem.read (Quic.DerIntPut.X86_64.key (os := os) b v).src 32)).length =
    Quic.DerIntPut.reference (slice v.mem.read (Quic.DerIntPut.X86_64.key (os := os) b v).src 32) at outS
  have sameR := first.sameKey
  change _ = q at sameR
  have sameS := second.sameKey
  change _ = r at sameS
  rw [sameR, show q.src = p.src by exact Quic.DerIntPut.address_zero p.src, sourceR, rlen] at outR
  rw [sameS, show r.src = address p.src 32 from rfl, sourceS, slen] at outS
  have untouchedR :
      ∀ addr, ¬ (region (address p.dst 2) p.r.bytes).Contains addr →
        ¬ (region q.written 8).Contains addr → t.cpu.mem.read addr = u.mem.read addr := by
    intro addr hR hCount
    apply outsideR addr
    · change ¬ (region (Quic.DerIntPut.X86_64.key (os := os) a u).dst
        (Quic.DerIntPut.reference (slice u.mem.read (Quic.DerIntPut.X86_64.key (os := os) a u).src 32)).length).Contains addr
      rw [sameR, show q.src = p.src from Quic.DerIntPut.address_zero p.src]
      change ¬ (region (address p.dst 2)
        (Quic.DerIntPut.reference (slice u.mem.read p.src 32)).length).Contains addr
      rwa [sourceR, rlen]
    · change ¬ (region (Quic.DerIntPut.X86_64.key (os := os) a u).written 8).Contains addr
      rwa [sameR]
  have untouchedS :
      ∀ addr, ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr →
        ¬ (region r.written 8).Contains addr → z.cpu.mem.read addr = v.mem.read addr := by
    intro addr hS hCount
    apply outsideS addr
    · change ¬ (region (Quic.DerIntPut.X86_64.key (os := os) b v).dst
        (Quic.DerIntPut.reference (slice v.mem.read (Quic.DerIntPut.X86_64.key (os := os) b v).src 32)).length).Contains addr
      rw [sameS]
      change ¬ (region (address p.dst (2+p.r.bytes))
        (Quic.DerIntPut.reference (slice v.mem.read (address p.src 32) 32)).length).Contains addr
      rwa [sourceS, slen]
    · change ¬ (region (Quic.DerIntPut.X86_64.key (os := os) b v).written 8).Contains addr
      rwa [sameS]
  have destValid := entry.geometry.valuesValid.2.1
  have bodyValid : (region (address p.dst 2) (p.r.bytes + p.s.bytes)).Valid :=
    regionSub destValid (by decide) (by omega)
  have bodyRight : address (address p.dst 2) p.r.bytes = address p.dst (2+p.r.bytes) := address_add _ _ _
  have rightOutside (i : Nat) (hi : i < p.r.bytes) :
      ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains (address (address p.dst 2) i) := by
    rw [← bodyRight]
    intro h
    have rnat := address_nat bodyValid (show p.r.bytes < p.r.bytes + p.s.bytes by omega)
    have inat := address_nat bodyValid (show i < p.r.bytes + p.s.bytes by omega)
    change (address (address p.dst 2) p.r.bytes).toNat ≤ (address (address p.dst 2) i).toNat ∧ _ at h
    rw [rnat, inat] at h
    omega
  have countOutside (i : Nat) (hi : i < p.r.bytes) :
      ¬ (region r.written 8).Contains (address (address p.dst 2) i) := by
    obtain ⟨_, inc⟩ := integerCountFits entry.geometry true 65
    have inDst : p.destination.Contains (address (address p.dst 2) i) := contains_subregion destValid (show 2 < 72 by decide)
      (show 2 + (p.r.bytes + p.s.bytes) ≤ 72 by omega)
      (contains_address bodyValid (show i < p.r.bytes + p.s.bytes by omega))
    exact fun h => entry.geometry.outputDisjoint.2.1 _ inDst (stackWritableInside (inc _ h))
  refine ⟨?_, outS, ?_⟩
  · rw [← outR]
    apply slice_ext
    intro i hi
    change i < p.r.bytes at hi
    rw [untouchedS _ (rightOutside i hi) (countOutside i hi)]
    apply writesOnlyStack
    exact fun h => entry.geometry.outputDisjoint.2.1 _
      (by rw [address_add]; exact contains_address destValid (show 2+i < 72 by omega))
      (stackWritableInside h)
  · intro addr excluded
    have notStack : ¬ (p.stackWritable os.profile).Contains addr := fun h => excluded (.inr h)
    have notBody : ¬ (region (address p.dst 2) (p.r.bytes+p.s.bytes)).Contains addr :=
      fun h => excluded (.inl h)
    obtain ⟨_, countR⟩ := integerCountFits entry.geometry false 32
    obtain ⟨_, countS⟩ := integerCountFits entry.geometry true 65
    have noR : ¬ (region (address p.dst 2) p.r.bytes).Contains addr :=
      fun h => notBody (Quic.DerIntPut.contains_mono (by omega) h)
    have noS : ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr := by
      rw [← bodyRight]
      exact fun h => notBody (contains_subregion bodyValid (show p.r.bytes < p.r.bytes + p.s.bytes by omega) (by omega) h)
    rw [untouchedS _ noS (fun h => notStack (countS _ h)), writesOnlyStack _ notStack,
      untouchedR _ noR (fun h => notStack (countR _ h)), startStack _ notStack]

end Quic.DerSigPut.X86_64
