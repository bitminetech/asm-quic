import Proofs.QuicDerSigPutARM64Second

set_option maxHeartbeats 1000000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntPut (address address_add address_nat contains_address contains_subregion region slice slice_ext)
open Quic.Put24.Contract (Load)

def PairBytes (os : OS) (p : Public) (before after : Memory) : Prop :=
  slice after.read8 (address p.dst 2) p.r.bytes =
      Quic.DerIntPut.reference (slice before.read8 p.src 32) ∧
  slice after.read8 (address p.dst (2 + p.r.bytes)) p.s.bytes =
      Quic.DerIntPut.reference (slice before.read8 (address p.src 32) 32) ∧
  MemFrame (fun a => (region (address p.dst 2) (p.r.bytes + p.s.bytes)).Contains a ∨
    (p.stackWritable os.profile).Contains a) before after

private theorem innerInput {os : OS} {p : Public} {size : Nat} {initial callee : Memory}
    (geo : Geometry os.profile p size) (frame : MemFrame (CallWritable os p) initial callee)
    (off : Nat) (fit : off + 32 ≤ 64) :
    slice callee.read8 (address p.src off) 32 = slice initial.read8 (address p.src off) 32 := by
  apply slice_ext
  intro i hi
  apply frame.outside
  rw [address_add]
  intro owns
  have inSource : p.source.Contains (address p.src (off+i)) :=
    contains_address geo.valuesValid.1 (by omega)
  exact owns.elim (fun h => (geometryValueSources geo).1 _ h inSource)
    (fun h => (geometryValueSources geo).2.2 _ (stackWritableInside h) inSource)

theorem pairBytes {os : OS} {l a b : Load os.profile} {s u t v z : State}
    (entry : Loaded os l s) (first : FirstCall os l a s u t) (second : SecondCall os l b s t v z) :
    PairBytes os (key (os := os) l s) s.mem z.mem := by
  let p := key (os := os) l s
  let q := integerKey os.profile p false 28
  let r := integerKey os.profile p true 60
  have rsize := (scalar_size (Quic.DerIntPut.length_slice s.mem.read8 p.src 32))
  have ssize := (scalar_size (Quic.DerIntPut.length_slice s.mem.read8 (address p.src 32) 32))
  obtain ⟨rlen, validR, capR⟩ := rsize
  obtain ⟨slen, validS, capS⟩ := ssize
  change 3 ≤ p.r.bytes at validR
  change p.r.bytes ≤ 35 at capR
  change 3 ≤ p.s.bytes at validS
  change p.s.bytes ≤ 35 at capS
  have startFrame : MemFrame (CallWritable os p) s.mem u.mem :=
    first.prologueMem.weaken (fun _ h => .inr h)
  have middleFrame : MemFrame (CallWritable os p) s.mem v.mem := by
    rw [second.middleMem]
    exact startFrame.trans (widenCall entry.geometry capR false 28 first.calleeMem)
  have sourceR := innerInput entry.geometry startFrame 0 (by decide)
  rw [Quic.DerIntPut.address_zero] at sourceR
  have sourceS := innerInput entry.geometry middleFrame 32 (by decide)
  have runR := first.calleeRun
  rw [← first.sameKey] at runR
  have runS := second.calleeRun
  rw [← second.sameKey] at runS
  obtain ⟨_, _, outR, outsideR, _⟩ := Quic.DerIntPut.ARM64.output os a u t _ first.loaded runR
  obtain ⟨_, _, outS, outsideS, _⟩ := Quic.DerIntPut.ARM64.output os b v z _ second.loaded runS
  change slice t.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) a u).dst
      (Quic.DerIntPut.reference (slice u.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) a u).src 32)).length =
    Quic.DerIntPut.reference (slice u.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) a u).src 32) at outR
  change slice z.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) b v).dst
      (Quic.DerIntPut.reference (slice v.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) b v).src 32)).length =
    Quic.DerIntPut.reference (slice v.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) b v).src 32) at outS
  rw [first.sameKey, show q.src = p.src by exact Quic.DerIntPut.address_zero p.src, sourceR, rlen] at outR
  rw [second.sameKey, show r.src = address p.src 32 from rfl, sourceS, slen] at outS
  have untouchedR :
      ∀ addr, ¬ (region (address p.dst 2) p.r.bytes).Contains addr →
        ¬ (region q.written 8).Contains addr → t.mem.read8 addr = u.mem.read8 addr := by
    intro addr hR hCount
    apply outsideR addr
    · change ¬ (region (Quic.DerIntPut.ARM64.key (os := os) a u).dst
        (Quic.DerIntPut.reference (slice u.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) a u).src 32)).length).Contains addr
      rw [first.sameKey, show q.src = p.src from Quic.DerIntPut.address_zero p.src]
      change ¬ (region (address p.dst 2)
        (Quic.DerIntPut.reference (slice u.mem.read8 p.src 32)).length).Contains addr
      rwa [sourceR, rlen]
    · change ¬ (region (Quic.DerIntPut.ARM64.key (os := os) a u).written 8).Contains addr
      rwa [first.sameKey]
  have untouchedS :
      ∀ addr, ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr →
        ¬ (region r.written 8).Contains addr → z.mem.read8 addr = v.mem.read8 addr := by
    intro addr hS hCount
    apply outsideS addr
    · change ¬ (region (Quic.DerIntPut.ARM64.key (os := os) b v).dst
        (Quic.DerIntPut.reference (slice v.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) b v).src 32)).length).Contains addr
      rw [second.sameKey]
      change ¬ (region (address p.dst (2+p.r.bytes))
        (Quic.DerIntPut.reference (slice v.mem.read8 (address p.src 32) 32)).length).Contains addr
      rwa [sourceS, slen]
    · change ¬ (region (Quic.DerIntPut.ARM64.key (os := os) b v).written 8).Contains addr
      rwa [second.sameKey]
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
    obtain ⟨_, inc⟩ := integerCountFits entry.geometry true 60
    have inDst : p.destination.Contains (address (address p.dst 2) i) := contains_subregion destValid (show 2 < 72 by decide)
      (show 2 + (p.r.bytes + p.s.bytes) ≤ 72 by omega)
      (contains_address bodyValid (show i < p.r.bytes + p.s.bytes by omega))
    exact fun h => entry.geometry.outputDisjoint.2.1 _ inDst (stackWritableInside (inc _ h))
  refine ⟨?_, outS, ?_⟩
  · rw [← outR]
    apply slice_ext
    intro i hi
    rw [untouchedS _ (rightOutside i hi) (countOutside i hi), second.middleMem]
  · have mem := twoCallMemory entry first second
    refine ⟨?_, mem.perm, mem.noLazy⟩
    intro addr excluded
    have notStack : ¬ (p.stackWritable os.profile).Contains addr := fun h => excluded (.inr h)
    have notBody : ¬ (region (address p.dst 2) (p.r.bytes+p.s.bytes)).Contains addr :=
      fun h => excluded (.inl h)
    obtain ⟨_, countR⟩ := integerCountFits entry.geometry false 28
    obtain ⟨_, countS⟩ := integerCountFits entry.geometry true 60
    have noR : ¬ (region (address p.dst 2) p.r.bytes).Contains addr :=
      fun h => notBody (Quic.DerIntPut.contains_mono (by omega) h)
    have noS : ¬ (region (address p.dst (2+p.r.bytes)) p.s.bytes).Contains addr := by
      rw [← bodyRight]
      exact fun h => notBody (contains_subregion bodyValid (show p.r.bytes < p.r.bytes + p.s.bytes by omega) (by omega) h)
    rw [untouchedS _ noS (fun h => notStack (countS _ h)), second.middleMem,
      untouchedR _ noR (fun h => notStack (countR _ h)), first.prologueMem.outside _ notStack]

end Quic.DerSigPut.ARM64
