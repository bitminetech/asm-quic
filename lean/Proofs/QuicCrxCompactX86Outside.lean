import Proofs.QuicCrxCompactX86CompactRun

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem wordCongr {m n : Bytes} {p : Word}
    (eq : ∀ i < 8, m (offset p i) = n (offset p i)) : word m p = word n p := by
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, eq 0 (by decide), eq 1 (by decide),
    eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide),
    eq 6 (by decide), eq 7 (by decide)]

theorem payloadOutside {k : Public} (valid : (blockLoan k).Valid)
    (m : Bytes) (p : Word) (taken len : Nat) (room : len ≤ capacity)
    (outer : ¬ (blockLoan k).Contains p) :
    payloadView m k.block taken len p = m p := by
  unfold payloadView
  dsimp only
  split
  · rename_i inside
    have pos : p = offset k.block (p-k.block).toNat := by
      unfold offset
      rw [BitVec.ofNat_toNat]
      bv_omega
    exfalso
    apply outer
    rw [pos]
    exact fitContains (offsetFits (blockLoan k) valid _ 1 (by show _ ≤ capacity; omega) (by decide) .read)
  · rfl

theorem disjointWriteAt {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (j : Nat)
    (lim : j+8 ≤ spaceSize) (v : Word) : encodeWord m (offset k.space j) v p = m p := by
  apply encodeWordUnchanged
  intro a h eq
  apply outer
  rw [eq, offsetAdd]
  exact fitContains (offsetFits (spaceLoan k) valid (j+a) 1
    (by show j+a+1 ≤ spaceSize; omega) (by decide) .read)

theorem headerOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (origin : Word) :
    headerView m k.space origin p = m p := by
  rw [headerView, disjointWriteAt valid outer _ takenOffset (by decide),
    disjointWriteAt valid outer _ baseOffset (by decide)]

private theorem shiftPairOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (take : Word) (i : Nat) (bound : i < 4)
    (first : Bool) : shiftPair m (slotAt k.space i) take first p = m p := by
  unfold shiftPair slotAt
  rw [offsetAdd, disjointWriteAt valid outer _ (rangesOffset+16*i+8) (by unfold rangesOffset spaceSize; omega),
    disjointWriteAt valid outer _ (rangesOffset+16*i) (by unfold rangesOffset spaceSize; omega)]

private theorem shiftRestOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (take : Word) (i n : Nat) (bound : i+n < 4) :
    shiftRest k.space take n i m p = m p := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [shiftRest, ih _ _ (by omega), shiftPairOutside valid outer _ _ _ (by omega)]

private theorem slidePairOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (i : Nat) (bound : i < 4) :
    slidePair m (slotAt k.space i) (slotAt k.space (i+1)) p = m p := by
  unfold slidePair slotAt
  rw [offsetAdd, disjointWriteAt valid outer _ (rangesOffset+16*i+8) (by unfold rangesOffset spaceSize; omega),
    disjointWriteAt valid outer _ (rangesOffset+16*i) (by unfold rangesOffset spaceSize; omega)]

private theorem slideRestOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (i n : Nat) (bound : i+n < 4) :
    slideRest k.space n i m p = m p := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [slideRest, ih _ _ (by omega), slidePairOutside valid outer _ _ (by omega)]

theorem rewriteOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (take : Word) (n : Nat) (bound : n < 4) :
    rewriteView k.space take n m p = m p := by
  unfold rewriteView
  split
  · rw [slideRestOutside valid outer _ 0 n (by omega),
      disjointWriteAt valid outer _ countOffset (by decide)]
    unfold shiftedView
    rw [shiftRestOutside valid outer _ _ 0 n (by omega), shiftPairOutside valid outer _ _ 0 (by decide)]
  · unfold shiftedView
    rw [shiftRestOutside valid outer _ _ 0 n (by omega), shiftPairOutside valid outer _ _ 0 (by decide)]

theorem compactOutside {os : OS} {k : Public} (geom : Geometry os.profile (linkedImage os.profile) k)
    {p : Word} (space : ¬ (spaceLoan k).Contains p) (block : ¬ (blockLoan k).Contains p)
    (m : Bytes) (orig take : Word) (n len : Nat) (bound : n < 4) (room : len ≤ capacity) :
    rewriteView k.space take n (compactIntermediate k m orig take len) p = m p := by
  rw [rewriteOutside geom.spaceValid space _ _ _ bound, compactIntermediate,
    payloadOutside geom.blockValid _ _ _ _ room block, headerOutside geom.spaceValid space]

end Quic.CrxCompact.X86_64
