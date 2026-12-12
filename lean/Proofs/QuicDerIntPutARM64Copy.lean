import Proofs.QuicDerIntPutARM64Header

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def copyStepTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 88 (address p.src (p.skip + i)) 1,
   writeAt p.entry 92 (address p.dst (p.prefixSize + i)) 1] ++
  sites p.entry [96, 100, 104, 108]

def copyTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (copyStepTrace p)

def copyMem (p : Public) (m : Memory) : Nat → Memory
  | 0 => headerMem p m
  | i+1 => (copyMem p m i).write8 (address p.dst (p.prefixSize + i))
      (m.read8 (address p.src (p.skip + i)))

theorem prefixSize_bound (p : Public) : p.prefixSize ≤ 3 := by
  unfold Public.prefixSize
  split <;> decide

theorem copyFrame {profile} (p : Public) (h : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    ByteFrame (fun a => (region p.dst (p.prefixSize + n)).Contains a ∨
      (region p.written 8).Contains a) m (copyMem p m n) := by
  induction n with
  | zero => exact headerFrame p h m
  | succ n ih =>
    have f := ih (by omega)
    refine ByteFrame.trans ⟨f.1, ?_⟩ (ByteFrame.byte (Or.inl ?_))
    · intro a ha
      exact f.2 a (fun q => ha (q.imp (contains_mono (by omega)) id))
    · have hv := h.destinationValid
      change p.dst.toNat + 35 ≤ 2^64 at hv
      apply contains_address
      · change p.dst.toNat + (p.prefixSize + (n+1)) ≤ 2^64
        omega
      · omega

theorem copyOutputs {profile} (p : Public) (h : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    ByteFrame (Outputs p) m (copyMem p m n) := by
  have f := copyFrame p h m n hn
  exact ⟨f.1, fun a ha => f.2 a (fun q => ha (q.imp (contains_mono hn) id))⟩

theorem readSrcCells {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s)
    (m : Memory) (f : ByteFrame (Outputs (key (os := os) l s)) s.mem m)
    (i : Nat) (hi : i < 32) :
    m.cells (address (src s) i) = s.mem.cells (address (src s) i) := by
  apply f.2
  intro out
  have srcInside := contains_address h.geometry.sourceValid hi
  exact out.elim (fun d => h.geometry.destinationSource _ d srcInside)
    (fun w => h.geometry.writtenSource _ w srcInside)

theorem copyStep {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (i : Nat) (hi : i < 32 - (key (os := os) l s).skip)
    (st : CopyState (key (os := os) l s) s t i)
    (stored : t.mem = copyMem (key (os := os) l s) s.mem i) :
    ∃ u, Executes l.actualEntry (copyStepTrace (key (os := os) l s) i) t u ∧
      CopyState (key (os := os) l s) s u (i + 1) ∧
      u.mem = copyMem (key (os := os) l s) s.mem (i + 1) := by
  let p := key (os := os) l s
  let b := l.actualEntry
  let n := 32 - p.skip
  let a := address p.src (p.skip + i)
  let d := address p.dst (p.prefixSize + i)
  let v := s.mem.read8 a
  let m := t.mem.write8 d v
  let is := [22, 23, 24, 25, 26, 27]
  change i < 32 - p.skip at hi
  have pc : t.pc = site b 22 := by
    have unequal : i ≠ 32-p.skip := by omega
    have pcNow := st.pc
    change t.pc = site p.entry (if i = 32 - p.skip then 28 else 22) at pcNow
    simpa [unequal] using pcNow
  have live := st.live
  have rsrc : r64 t .x0 = a := st.source
  have rdst : r64 t .x1 = d := st.destination
  have rc : r64 t .x3 = BitVec.ofNat 64 (n - i) := st.count
  have lr := st.link
  have prefixBound := prefixSize_bound p
  have skipBound : p.skip < 32 := (reference_split (length_slice s.mem.read8 (src s) 32)).1
  have sourceIndex : p.skip + i < 32 := by omega
  have destIndex : p.prefixSize + i < 35 := by omega
  have f : ByteFrame (Outputs p) s.mem t.mem := by
    rw [stored]
    exact copyOutputs p h.geometry _ _ (by omega)
  have f' : ByteFrame (Outputs p) s.mem m :=
    f.trans (ByteFrame.byte (Or.inl (contains_address h.geometry.destinationValid destIndex)))
  have img : HasImage b t.mem := ByteFrame.image h f
  have img' : HasImage b m := ByteFrame.image (t := t.setMem m) h f'
  have cell : t.mem.cells a = s.mem.cells a := readSrcCells h _ f _ sourceIndex
  have read : t.mem.canRead a 1 = true :=
    (byteLoadAccess s.mem t.mem a cell).trans (h.sourceReadable _ sourceIndex)
  have bytes : t.mem.read8 a = v := by simp only [v, Memory.read8, cell]
  have write : t.mem.canWrite d 1 = true :=
    (byteStoreAccess s.mem t.mem d 1 f.1).trans (h.destinationWritable _ destIndex)
  have cnt : BitVec.ofNat 64 (n - i) - 1#64 = BitVec.ofNat 64 (n - (i+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by dsimp [n]; omega : n-i < 2^64),
      Nat.mod_eq_of_lt (by dsimp [n]; omega : n-(i+1) < 2^64)]
    dsimp [n]
    omega
  have low (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v := by bv_omega
  have z : BitVec.ofNat 64 (n-(i+1)) = 0#64 ↔ i+1 = n := by
    rw [← BitVec.toNat_inj]
    simp [Nat.mod_eq_of_lt (by dsimp [n]; omega : n-(i+1) < 2^64)]
    dsimp [n]
    omega
  simp [r64, State.readReg64, RegFile.read] at rsrc rdst rc lr
  have ready : BlockReady b is t := by
    simp only [m] at img'
    simp [is, BlockReady, scalar, allowed, r64, r32, use, address_zero, State.readReg64, State.readReg32,
      State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
      pc, live, rsrc, rdst, rc, bytes, read, write, img, img', low, cnt]
  have obs : blockTrace b is t = copyStepTrace p i := by
    simp [is, blockTrace, scalar, observation, copyStepTrace, sites, show p.entry = b from rfl,
      r64, r32, use, address_zero, State.readReg64, State.readReg32, State.setPC, State.setPState,
      State.setMem, State.writeReg64, RegFile.read, RegFile.write, rsrc, rdst, a, d]
  refine ⟨blockEnd b is t, obs ▸ blockVerified ready, ?_, ?_⟩
  · change CopyState p s (blockEnd b is t) (i + 1)
    have aa : a + 1#64 = address p.src (p.skip + (i+1)) := by
      dsimp only [a]
      rw [address_next, Nat.add_assoc]
    have ad : d + 1#64 = address p.dst (p.prefixSize + (i+1)) := by
      dsimp only [d]
      rw [address_next, Nat.add_assoc]
    constructor <;> first
    | exact st.frame.trans (blockFrame ready)
    | simp [is, blockEnd, scalar, r64, r32, use, State.readReg64, State.readReg32,
        State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
        rsrc, rdst, rc, cnt, z, aa, ad, lr, live, show p.entry = b from rfl, show 32-p.skip = n from rfl] <;>
      split <;> simp_all
  · change (blockEnd b is t).mem = copyMem p s.mem (i+1)
    have suffix : copyMem p s.mem (i+1) = m := by simp [copyMem, stored, m, d, v, a] <;> rfl
    rw [suffix]
    simp [is, blockEnd, scalar, r64, r32, use, address_zero, State.readReg64, State.readReg32,
      State.setPC, State.setPState, State.setMem, State.writeReg64, RegFile.read, RegFile.write,
      rsrc, rdst, rc, bytes, low, cnt, z, m] <;> split <;> rfl

theorem copyLoop {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (initial : CopyState (key (os := os) l s) s t 0)
    (memory : t.mem = headerMem (key (os := os) l s) s.mem)
    (i : Nat) (hi : i ≤ 32 - (key (os := os) l s).skip) :
    ∃ u, Executes l.actualEntry (copyTrace (key (os := os) l s) i) t u ∧
      CopyState (key (os := os) l s) s u i ∧ u.mem = copyMem (key (os := os) l s) s.mem i := by
  induction i with
  | zero => exact ⟨t, .stop t, initial, memory⟩
  | succ i ih =>
    obtain ⟨u, run, st, mem⟩ := ih (by omega)
    obtain ⟨v, iter, st', mem'⟩ := copyStep h i (by omega) st mem
    refine ⟨v, ?_, st', mem'⟩
    rw [copyTrace, List.range_succ, List.flatMap_append]
    exact join run iter

end Quic.DerIntPut.ARM64
