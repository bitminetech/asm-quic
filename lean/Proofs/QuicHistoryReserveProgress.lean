import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveOutcome

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


variable {d i j : Nat} {m : Bytes}

theorem copyByte (s m : Bytes) (src dst i : Nat) (hi : i < 8) :
    (Write.mk dst 8 (readLE s src 8)).apply m (dst+i) = s (src+i) := by
  apply UInt8.toNat_inj.mp
  rw [Carve.writeAt _ _ _ _ _ hi,Carve.read8]
  have h0 := (s (src+0)).toNat_lt
  have h1 := (s (src+1)).toNat_lt
  have h2 := (s (src+2)).toNat_lt
  have h3 := (s (src+3)).toNat_lt
  have h4 := (s (src+4)).toNat_lt
  have h5 := (s (src+5)).toNat_lt
  have h6 := (s (src+6)).toNat_lt
  have h7 := (s (src+7)).toNat_lt
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reduceMul,Nat.reducePow] <;> omega

def progress (a : Input) (m : Bytes) (d n : Nat) : Bytes := fun i =>
  if d ≤ i ∧ i < d+n then a.readByte (keptStart a + (i-d)) else m i

theorem beginCopy (a : Input) (m : Bytes) (d : Nat) : progress a m d 0 = m := by
  funext i
  exact if_neg (by omega)

theorem nextWord (a : Input) (m : Bytes) (d n : Nat) :
    (Write.mk (d+n) 8 (readLE a.readByte (keptStart a+n) 8)).apply (progress a m d n) =
      progress a m d (n+8) := by
  funext i
  by_cases inside : d+n ≤ i ∧ i < d+n+8
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le inside.1
    rw [copyByte _ _ _ _ j (by omega), progress,if_pos (by omega)]
    congr 1
    omega
  · rw [Write.apply, if_neg inside]
    unfold progress
    split <;> split <;> first | rfl | omega

structure CopyPlan (a : Input) (m : Bytes) (d : Nat) : Prop where
  aligned : d % 8 = 0
  within : d + 24*(retained a).length ≤ a.bytes
  source : keptStart a + 24*(retained a).length ≤ a.bytes
  safe : d ≤ keptStart a ∨ keptStart a + 24*(retained a).length ≤ d
  original : ∀ i, keptStart a ≤ i → i < keptStart a + 24*(retained a).length → m i = a.readByte i

theorem sourceEnd (a : Input) :
    keptStart a + 24*(retained a).length =
      payload a.historyBlock + 24*a.history.entries.length := by
  unfold keptStart
  have := retainedLength a
  omega

theorem ownedAligned (r : Resources a) {x : Extent}
    (hx : x ∈ a.sentBlock :: a.historyBlock.toList) : x.start % 8 = 0 := by
  obtain ⟨b,hb,_,rfl⟩ := r.owned x hx
  obtain ⟨lo,_,alignment,_⟩ := r.heap.headers _ hb
  have block : b.offset % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd b.offset (Nat.dvd_of_mod_eq_zero (block_aligned lo)),alignment]
  have start := r.heap.startAligned
  change (r.heap.start + b.offset) % 8 = 0
  omega

theorem oldAligned (r : Resources a) : payload a.historyBlock % 8 = 0 := by
  cases eq : a.historyBlock with
  | none => rfl
  | some x =>
    have h := ownedAligned r (x := x) (by simp [eq])
    change (x.start + 16) % 8 = 0
    omega

theorem inPlace (l : Layout a) : CopyPlan a a.readByte (payload a.historyBlock) := by
  have bound := (oldBounds l).1
  have := (historySpace l).1
  have := retainedLength a
  refine ⟨oldAligned l.resources,by omega,by rw [sourceEnd];omega,.inl (Nat.le_add_right _ _),fun _ _ _ => rfl⟩

theorem moved (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    CopyPlan a ((result a.readByte (requestBytes a)).after a.readByte)
      (payload (some (blockFor a base want))) := by
  have bound := (newBounds l ok).1
  have := selectedCapacity _ ok
  refine ⟨?_,by omega,(inPlace l).source,?_,?_⟩
  · have chosen := Carve.choose (h := l.resources.heap) ok
    have align := (offset_free_bounds l.resources.heap chosen.found).1
    have start := l.resources.heap.startAligned
    change (a.heap.start + base + 16) % 8 = 0
    rw [l.resources.region]
    dsimp only
    omega
  · have al := allocation l.resources ok
    rw [show blockExtent l.resources.heap.start (Carve.lower base want) = blockFor a base want by
      unfold blockFor;rw [l.resources.region];rfl] at al
    obtain ⟨_,_,_,_,_,_,_,_,room,fresh⟩ := al
    have old := (historySpace l).2
    have count := (historySpace l).1
    change (blockFor a base want).start+16 ≤ _ ∨ _ ≤ (blockFor a base want).start+16
    rw [sourceEnd]
    have size : 16 ≤ (blockFor a base want).bytes := Nat.le_trans (Nat.le_add_left _ _) room
    unfold keptStart
    cases e : a.historyBlock <;> rw [e] at old
    · change a.history.capacity = 0 at old
      right;rw [show payload none = 0 by rfl];omega
    · rename_i x
      have sep := fresh x (by simp [e])
      have fit : 16 + a.history.capacity*24 ≤ x.bytes := old.2
      unfold Extent.Disjoint at sep
      simp only [payload, Option.elim_some]
      omega
  · intro i lo hi
    rw [sourceEnd] at hi
    have count := (historySpace l).1
    apply Carve.payloadKept l.resources.heap ok
    cases e : a.historyBlock with
    | none =>
      have cap := (historySpace l).2
      rw [e] at cap
      change a.history.capacity = 0 at cap
      unfold keptStart at lo
      omega
    | some x =>
      have block := (historySpace l).2
      obtain ⟨b,hb,live,eq⟩ := l.resources.owned x (by simp [e])
      unfold keptStart at lo
      rw [e,eq] at lo hi block
      have fit : 16 + a.history.capacity*24 ≤ blockBytes b.order := block.2
      change l.resources.heap.start + b.offset + 16 + _ ≤ i at lo
      change i < l.resources.heap.start + b.offset + 16 + _ at hi
      refine ⟨b,hb,live,?_⟩
      unfold Carve.Payload headerBytes
      omega

theorem CopyPlan.read (plan : CopyPlan a m d)
    (hi : i < (retained a).length) (hj : j + 8 ≤ 24) :
    readLE (progress a m d (24*i)) (keptStart a + 24*i + j) 8 =
      readLE a.readByte (keptStart a + 24*i + j) 8 := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_ofFn]
  have := plan.safe
  rw [progress,if_neg (by omega)]
  exact plan.original _ (by omega) (by omega)

def copyStep (m : Bytes) (src dest : Nat) :=
  publish m dest (readLE m src 8) (readLE m (src+8) 8) (readLE m (src+16) 8)

theorem CopyPlan.advance (plan : CopyPlan a m d) (hi : i < (retained a).length) :
    copyStep (progress a m d (24*i)) (keptStart a + 24*i) (d+24*i) =
      progress a m d (24*(i+1)) := by
  have fst := plan.read (j := 0) hi (by decide)
  simp only [Nat.add_zero] at fst
  unfold copyStep publish
  rw [fst,plan.read hi (by decide),plan.read hi (by decide),nextWord]
  simp only [Nat.add_assoc]
  rw [nextWord,nextWord,show 24*i+8+8+8 = 24*(i+1) by omega]

theorem CopyPlan.skip (plan : CopyPlan a m d) (same : d = keptStart a ∨ (retained a).length = 0) :
    compact a m d = m := by
  funext i
  unfold compact
  split
  next hit =>
    rcases same with eq|empty
    · rw [show keptStart a+(i-d) = i by omega]
      exact (plan.original _ (by omega) (by omega)).symm
    · omega
  next => rfl

end Quic.HistoryReserve.Registered
