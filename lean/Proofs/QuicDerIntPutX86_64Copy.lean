import Proofs.QuicDerIntPutX86_64Header

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

def copyStepTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 74 (address p.src (p.skip + i)) 1,
   writeAt p.entry 77 (address p.dst (p.prefixSize + i)) 1] ++
  sites p.entry [79, 83, 87, 90]

def copyTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (copyStepTrace p)

def copyMem (p : Public) (m : Mem) : Nat → Mem
  | 0 => headerMem p m
  | i+1 => (copyMem p m i).writeSize .b (address p.dst (p.prefixSize + i))
      ((m.read (address p.src (p.skip + i))).setWidth 64)

theorem prefixSize_bound (p : Public) : p.prefixSize ≤ 3 := by
  unfold Public.prefixSize
  split <;> decide

theorem headerFrame {profile} (p : Public) (h : EntryGeometry profile p) (m : Mem) :
    ByteFrame (fun a => (region p.dst p.prefixSize).Contains a ∨
      (region p.written 8).Contains a) m (headerMem p m) := by
  have hd (i : Nat) (hi : i < p.prefixSize) :
      (region p.dst p.prefixSize).Contains (address p.dst i) := by
    have hm : p.prefixSize ≤ 35 := by unfold Public.prefixSize; split <;> decide
    have hg : (region p.dst p.prefixSize).Valid := by
      have hh := h.destinationValid
      change p.dst.toNat + 35 ≤ 2^64 at hh
      change p.dst.toNat + p.prefixSize ≤ 2^64
      omega
    exact contains_address hg hi
  have ht0 : p.prefixSize > 0 := by unfold Public.prefixSize; split <;> decide
  have ht1 : p.prefixSize > 1 := by unfold Public.prefixSize; split <;> decide
  unfold headerMem lengthMem padMem tagMem
  refine ByteFrame.trans ?_ (ByteFrame.word fun i hi => Or.inr (contains_address h.writtenValid hi))
  refine ByteFrame.trans ?_ (ByteFrame.byte (Or.inl (hd 1 ht1)))
  have tag := ByteFrame.byte (m := m) (v := 2#64) (allowed := fun a =>
    (region p.dst p.prefixSize).Contains a ∨ (region p.written 8).Contains a) (Or.inl (hd 0 ht0) :
    (region p.dst p.prefixSize).Contains (address p.dst 0) ∨ (region p.written 8).Contains (address p.dst 0))
  rw [address_zero] at tag
  by_cases pad : p.pad = true
  · simp only [pad, if_true]
    exact tag.trans (ByteFrame.byte (Or.inl (hd 2 (by simp [Public.prefixSize, pad]))))
  · simpa only [pad, if_false] using tag


theorem copyFrame {profile} (p : Public) (h : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    ByteFrame (fun a => (region p.dst (p.prefixSize + n)).Contains a ∨
      (region p.written 8).Contains a) m (copyMem p m n) := by
  induction n with
  | zero => exact headerFrame p h m
  | succ n ih =>
    have f := ih (by omega)
    refine ByteFrame.trans ?_ (ByteFrame.byte (Or.inl ?_))
    · intro a ha
      exact f a (fun q => ha (q.imp (contains_mono (by omega)) id))
    · have hv := h.destinationValid
      change p.dst.toNat + 35 ≤ 2^64 at hv
      apply contains_address
      · change p.dst.toNat + (p.prefixSize + (n+1)) ≤ 2^64
        omega
      · omega

theorem copyOutputs {profile} (p : Public) (h : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    ByteFrame (Outputs p) m (copyMem p m n) := by
  have f := copyFrame p h m n hn
  exact fun a ha => f a (fun q => ha (q.imp (contains_mono hn) id))

theorem copyStep {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (i : Nat) (hi : i < 32 - (key (os := os) l g.cpu).skip)
    (st : CopyState (key (os := os) l g.cpu) g.cpu t i)
    (stored : t.mem = copyMem (key (os := os) l g.cpu) g.cpu.mem i) :
    ∃ u, Executes l.actualEntry (copyStepTrace (key (os := os) l g.cpu) i) t u ∧
      CopyState (key (os := os) l g.cpu) g.cpu u (i + 1) ∧
      u.mem = copyMem (key (os := os) l g.cpu) g.cpu.mem (i + 1) := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let n := 32 - p.skip
  let a := address p.src (p.skip + i)
  let d := address p.dst (p.prefixSize + i)
  let v := g.cpu.mem.read a
  let m := t.mem.writeSize .b d (v.setWidth 64)
  let is : List Index := [⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩]
  change i < n at hi
  have unequal : i ≠ n := by omega
  have hx := st.pc
  change t.rip = address b (if i = n then 92 else 74) at hx
  have pc : t.rip = address b 74 := by simpa [unequal] using hx
  have rsrc : t.regs.rdi = a := st.source
  have rdst : t.regs.rsi = d := st.destination
  have rc : t.regs.rcx = BitVec.ofNat 64 (n - i) := st.count
  have live := st.live
  have stk := st.stack
  have prefixBound := prefixSize_bound p
  have skipBound : p.skip < 32 := (reference_split (length_slice g.cpu.mem.read g.cpu.regs.rdi 32)).1
  have sourceIndex : p.skip + i < 32 := by dsimp [n] at hi; omega
  have destIndex : p.prefixSize + i < 35 := by dsimp [n] at hi; omega
  have f : ByteFrame (Outputs p) g.cpu.mem t.mem := by
    rw [stored]
    exact copyOutputs p h.geometry _ _ (by omega)
  have f' : ByteFrame (Outputs p) g.cpu.mem m :=
    f.trans (ByteFrame.byte (Or.inl (contains_address h.geometry.destinationValid destIndex)))
  have img : HasImage b t.mem := f.image h
  have img' : HasImage b m := f'.image h
  have ret := f.stack h
  have ret' : (t.mem.writeSize .b d (v.setWidth 64)).readSize .q g.cpu.regs.rsp = callReturn l :=
    f'.stack h
  have bytes : byteWord t 0 = v.setWidth 64 := by
    simp [byteWord, rsrc, address_zero]
    exact congrArg (BitVec.setWidth 64) (f.input h _ sourceIndex)
  have mask : v.setWidth 64 &&& 255#64 = v.setWidth 64 := byteMask v 8 (by decide) (by decide)
  have hn : 0 < n-i := by omega
  have hb : n-i ≤ 32 := by dsimp [n]; omega
  have flag (fl : Flags) :=
    countFlags (n-i) hn hb fl
  have cnt := sub_one (n-i) hn hb
  have dwordN := dword_small (n-i) (by omega)
  have dwordN' := dword_small (n-(i+1)) (by omega)
  have endFlag (fl : Flags) :
      (Flags.sub .d (BitVec.ofNat 64 (n-i)) 1#64 fl).zf = decide (n-i=1) := by
    simpa only [dwordN] using flag fl
  have last : n-i = 1 ↔ i+1=n := by omega
  have ready : BlockReady b is t := by
    change HasImage b (t.mem.writeSize .b d (v.setWidth 64)) at img'
    simp [is, BlockReady, offset, offsets, scalar, branch, atPC, Cc.eval, write, store, Size.mask,
      cmp, arithmetic, Regs.set, Regs.get, reg, pc, live, bytes, mask, rsrc, rdst, rc, stk,
      img, img', ret, ret', h.canonical]
  have obs : blockTrace b is t = copyStepTrace p i := by
    simp [is, blockTrace, scalar, observe, inst, encodings, atPC, branch, Cc.eval, write,
      cmp, store, arithmetic, copyStepTrace, sites, event, readAt, writeAt, Ea.addr, Ea.offset,
      pc, rsrc, rdst, a, d, Regs.get, Regs.set, show p.entry = b from rfl]
  refine ⟨blockEnd b is t, obs ▸ blockVerified (codeCanonical h) ready, ?_, ?_⟩
  · change CopyState p g.cpu (blockEnd b is t) (i+1)
    have aa : a + 1#64 = address p.src (p.skip + (i+1)) := by
      dsimp only [a]; rw [address_next, Nat.add_assoc]
    have ad : d + 1#64 = address p.dst (p.prefixSize + (i+1)) := by
      dsimp only [d]; rw [address_next, Nat.add_assoc]
    have countNext : n-i-1 = n-(i+1) := by omega
    have defN : 32-p.skip = n := rfl
    constructor <;> first
    | exact st.frame.trans (blockFrame (is := is))
    | simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, store, cmp, arithmetic,
        reg, Regs.get, Regs.set, rsrc, rdst, rc, live, stk, endFlag, last, cnt, dwordN, dwordN',
        countNext, aa, ad, show p.entry = b from rfl, defN] <;> split <;> simp_all
  · change (blockEnd b is t).mem = copyMem p g.cpu.mem (i+1)
    simp [is, blockEnd, scalar, branch, atPC, Cc.eval, write, store, Size.mask, cmp, arithmetic,
      reg, Regs.get, Regs.set, rsrc, rdst, rc, bytes, mask, copyMem, d, stored, v, a] <;> rfl

theorem copyLoop {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (initial : CopyState (key (os := os) l g.cpu) g.cpu t 0)
    (memory : t.mem = headerMem (key (os := os) l g.cpu) g.cpu.mem)
    (i : Nat) (hi : i ≤ 32 - (key (os := os) l g.cpu).skip) :
    ∃ u, Executes l.actualEntry (copyTrace (key (os := os) l g.cpu) i) t u ∧
      CopyState (key (os := os) l g.cpu) g.cpu u i ∧ u.mem = copyMem (key (os := os) l g.cpu) g.cpu.mem i := by
  induction i with
  | zero => exact ⟨t, .stop t, initial, memory⟩
  | succ i ih =>
    obtain ⟨u, run, st, mem⟩ := ih (by omega)
    obtain ⟨v, iter, st', mem'⟩ := copyStep h i (by omega) st mem
    refine ⟨v, ?_, st', mem'⟩
    rw [copyTrace, List.range_succ, List.flatMap_append]
    exact executesJoin run iter

end Quic.DerIntPut.X86_64
