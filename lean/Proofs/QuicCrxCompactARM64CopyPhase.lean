import Proofs.QuicCrxCompactARM64Publish
import Proofs.QuicCrxCompactARM64Frame
import Proofs.QuicCrxCompactSlotView

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def payloadView (m : Bytes) (block : Word) (taken length : Nat) : Bytes :=
  fun p =>
    let i := (p-block).toNat
    if i < length then m (offset block (taken+i)) else m p

def headerView (m : Bytes) (space newBase : Word) : Bytes :=
  encodeWord (encodeWord m (offset space baseOffset) newBase) (offset space takenOffset) 0

def publishCopyTrace (base space block : Word) (taken length : Nat) : List Observation :=
  publishTrace base space ++ copyTrace base (offset block taken) block 0 length

theorem blockContainsOffset {k : Public} (geom : (blockLoan k).Valid) {i : Nat} (bound : i < capacity) :
    (blockLoan k).Contains (offset k.block i) :=
  fitContains (offsetFits _ geom i 1 (by show i+1 ≤ capacity; omega) (by decide) .read)

theorem spaceContainsOffset {k : Public} (geom : (spaceLoan k).Valid) {i : Nat} (bound : i < spaceSize) :
    (spaceLoan k).Contains (offset k.space i) :=
  fitContains (offsetFits _ geom i 1 (by show i+1 ≤ spaceSize; omega) (by decide) .read)

def ReadPreserved (s t : State) : Prop :=
  ∀ p n, s.cpu.mem.canRead p n = true → t.cpu.mem.canRead p n = true

theorem publishCopy {os : OS} {s : State} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (pc : s.cpu.pc = site k.entry 33) (live : s.cpu.status = .Running)
    (img : Image k.entry s.cpu.mem)
    (away : ∀ i : Fin words.length, site k.entry i.val ≠ k.resume)
    (spaceReg : reg s.cpu 0#5 = k.space) (blockReg : reg s.cpu 1#5 = k.block)
    (spaceWrite : s.cpu.mem.canWrite k.space spaceSize = true)
    (blockWrite : s.cpu.mem.canWrite k.block capacity = true)
    (blockRead : s.cpu.mem.canRead k.block capacity = true)
    (takePos : 0 < (reg s.cpu 4#5).toNat)
    (takeEnd : (reg s.cpu 4#5).toNat ≤ (reg s.cpu 5#5).toNat)
    (room : (reg s.cpu 5#5).toNat ≤ capacity) :
    let taken := (reg s.cpu 4#5).toNat
    let n := (reg s.cpu 5#5).toNat - taken
    ∃ t, Chain (step k.entry k.resume) s (publishCopyTrace k.entry k.space k.block taken n) t ∧
      t.cpu.pc = site k.entry 44 ∧ t.cpu.status = .Running ∧ Image k.entry t.cpu.mem ∧
      frame s t ∧ ReadPreserved s t ∧
      (∀ r : BitVec 5, r.toNat < 3 ∨ r = 4#5 → reg t.cpu r = reg s.cpu r) ∧
      t.cpu.mem.read8 = headerView (payloadView s.cpu.mem.read8 k.block taken n) k.space
        (reg s.cpu 3#5 + reg s.cpu 4#5) := by
  dsimp only
  let a := published k.entry s
  let taken := (reg s.cpu 4#5).toNat
  let n := (reg s.cpu 5#5).toNat - taken
  have codeValid := geom.readValid (codeLoan (linkedImage os.profile) k) (by simp [reads])
  have codeSize : (codeLoan (linkedImage os.profile) k).size = 288 := by cases os <;> rfl
  have apart : ∀ i j, i < 16 → j < 288 → offset (reg s.cpu 0) (baseOffset+i) ≠ offset k.entry j := by
    intro i j hi hj eq
    change offset (reg s.cpu 0#5) (baseOffset+i) = _ at eq
    rw [spaceReg] at eq
    have first := spaceContainsOffset geom.spaceValid (i := baseOffset+i)
      (by unfold baseOffset spaceSize; omega)
    have second := fitContains (offsetFits _ codeValid j 1 (by omega) (by decide) .fetch)
    exact geom.spaceReadSeparate _ (by simp [reads]) _ first (eq ▸ second)
  have active := publishStep pc live img away
    (by change s.cpu.mem.canWrite (reg s.cpu 0#5) spaceSize = true; rw [spaceReg]; exact spaceWrite) apart
  have aPerm : a.cpu.mem.perm = s.cpu.mem.perm := publishPerm s.cpu
  have aImg : Image k.entry a.cpu.mem := publishImage img apart
  have aRead (q : Word) (n : Nat) (h : s.cpu.mem.canRead q n = true) :
      a.cpu.mem.canRead q n = true :=
    wordReadPermPreserved _ _ _ _ _ (wordReadPermPreserved _ _ _ _ _ h)
  have aRegs (r : BitVec 5) (keep : r ≠ 3#5) (keep5 : r ≠ 5#5)
      (keep6 : r ≠ 6#5) (keep8 : r ≠ 8#5) : reg a.cpu r = reg s.cpu r := by
    simp [a, published, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, keep, keep5, keep6, keep8]
  have aBlock : reg a.cpu 1 = k.block := (aRegs 1#5 (by decide) (by decide) (by decide) (by decide)).trans blockReg
  have aSource : reg a.cpu 6 = offset k.block taken := by
    simp [a, published, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, offset, taken, blockReg]
  have len : (reg a.cpu 5).toNat = n := by
    have v : reg a.cpu 5 = reg s.cpu 5#5 - reg s.cpu 4#5 := by
      simp [a,published,State.setPC,State.setMem,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
    rw [v,checkedWordSub _ _ takeEnd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have h := (reg s.cpu 5#5).isLt; omega
  have aCount : reg a.cpu 8 = 0 := by
    simp [a,published,State.setPC,State.setMem,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  have separate : (Region.mk k.block capacity).Disjoint ⟨k.entry,288⟩ := by
    have code : codeLoan (linkedImage os.profile) k = ⟨k.entry,288⟩ := by
      cases os <;> rfl
    rw [← code]
    exact geom.blockReadSeparate _ (by simp [reads])
  have validCode : (Region.mk k.entry 288).Valid := by cases os <;> exact codeValid
  have wr : a.cpu.mem.canWrite k.block capacity = true :=
    (writePermUnchanged aPerm _ _).trans blockWrite
  have assign := initialCopyLoan (s := a) rfl (show a.cpu.status = .Running from live) aImg aCount len aSource aBlock takePos
    (by show taken+n ≤ capacity; unfold n taken; omega) geom.blockValid validCode separate
    (aRead _ _ blockRead) wr
  obtain ⟨t,tail,facts⟩ := copyLoop assign away
  have frameA : frame s a := by
    refine ⟨?_, ?_, aPerm, rfl⟩
    · intro r h
      have n3 : r ≠ 3#5 := by rintro rfl; contradiction
      have n5 : r ≠ 5#5 := by rintro rfl; contradiction
      have n6 : r ≠ 6#5 := by rintro rfl; contradiction
      have n8 : r ≠ 8#5 := by rintro rfl; contradiction
      simp [a,published,State.setPC,State.setMem,State.writeReg64,RegFile.read,RegFile.write,n3,n5,n6,n8]
    · cases s
      rfl
  have f : frame s t := frameTrans frameA ⟨facts.saved,facts.core,facts.permissions,facts.outside⟩
  refine ⟨t, ?_, facts.pc, facts.live, facts.image, f, ?_, ?_, ?_⟩
  · change Chain (step k.entry k.resume) s (publishTrace k.entry (reg s.cpu 0#5)) a at active
    rw [spaceReg] at active
    unfold publishCopyTrace
    rw [aSource, aBlock] at tail
    exact chainAppend active tail
  · exact fun q n h => facts.readGrants q n (aRead q n h)
  · intro r h
    have n3 : r ≠ 3#5 := by rintro rfl; simp at h
    have n5 : r ≠ 5#5 := by rintro rfl; simp at h
    have n6 : r ≠ 6#5 := by rintro rfl; simp at h
    have n7 : r ≠ 7#5 := by rintro rfl; simp at h
    have n8 : r ≠ 8#5 := by rintro rfl; simp at h
    exact (facts.preservedRegs r n7 n8).trans (aRegs r n3 n5 n6 n8)
  · have amem : a.cpu.mem.read8 = headerView s.cpu.mem.read8 k.space (reg s.cpu 3#5 + reg s.cpu 4#5) := by
      change (publishedMemory s.cpu).read8 = _
      rw [publishMemoryView]
      change headerView s.cpu.mem.read8 (reg s.cpu 0#5) _ = _
      rw [spaceReg]
      rfl
    have headerOutside (m : Bytes) (p : Word) (inside : (blockLoan k).Contains p) :
        headerView m k.space (reg s.cpu 3#5 + reg s.cpu 4#5) p = m p := by
      unfold headerView
      rw [encodeWordUnchanged, encodeWordUnchanged] <;>
        intro j hj eq <;> rw [offsetAdd] at eq
      · have loc := spaceContainsOffset geom.spaceValid (i := baseOffset+j)
          (by unfold baseOffset spaceSize; omega)
        exact geom.separation p (eq ▸ loc) inside
      · have loc := spaceContainsOffset geom.spaceValid (i := takenOffset+j)
          (by unfold takenOffset spaceSize; omega)
        exact geom.separation p (eq ▸ loc) inside
    funext p
    let i := (p-k.block).toNat
    by_cases copied : i < n
    · have address : p = offset k.block i := by unfold i offset; rw [BitVec.ofNat_toNat]; bv_omega
      have it := facts.copied i (by omega) (by omega : i < 0+n)
      rw [aBlock, aSource, offsetAdd, ← address, amem] at it
      rw [it, headerOutside _ _ (blockContainsOffset geom.blockValid (by unfold n taken at *; omega)),
        headerOutside _ _ (address ▸ blockContainsOffset geom.blockValid (by unfold n taken at *; omega))]
      exact if_pos copied |>.symm
    · have kept := facts.unchanged p (fun j _ hi eq => by
          rw [aBlock] at eq
          have num : (p-k.block).toNat = j := by
            rw [eq]
            have sub : offset k.block j - k.block = BitVec.ofNat 64 j := by unfold offset; bv_omega
            rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
            unfold n taken at *
            omega
          apply copied
          change (p-k.block).toNat < n
          rw [num]
          simpa only [Nat.zero_add] using hi)
      rw [kept, amem]
      unfold headerView encodeWord
      dsimp only
      split <;> (try rfl)
      split <;> (try rfl)
      exact (if_neg copied).symm

end Quic.CrxCompact.ARM64
