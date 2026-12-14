import Expected.QuicCvPutBaseline
import Init.Data.ByteArray.Lemmas

namespace Quic.CvPut

open Quic.Baseline
open Quic.Put24.Contract (Load LoadPreserved)

theorem offset_add (b : Address) (i j : Nat) :
    atOffset (atOffset b i) j = atOffset b (i + j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem offset_nat (valid : (Region.mk b n).Valid) (inside : i < n) :
    (atOffset b i).toNat = b.toNat + i := by
  have bound : b.toNat + i < 2 ^ 64 := by
    simp only [Region.Valid] at valid
    omega
  have small : i < 2 ^ 64 := by omega
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bound]

theorem inside_offset {r : Region} (valid : r.Valid) (inside : i < r.size) :
    r.Contains (atOffset r.base i) := by
  have nat := offset_nat valid inside
  unfold Region.Contains
  rw [nat]
  omega

theorem at_offset_of_inside {r : Region} (valid : r.Valid) (inside : r.Contains a) :
    ∃ i < r.size, a = atOffset r.base i := by
  let i := a.toNat - r.base.toNat
  have small : i < r.size := by
    unfold Region.Contains at inside
    omega
  refine ⟨i, small, BitVec.eq_of_toNat_eq ?_⟩
  rw [offset_nat valid small]
  unfold Region.Contains at inside
  omega

theorem offset_unique {r : Region} (valid : r.Valid) (hi : i < r.size) (hj : j < r.size)
    (same : atOffset r.base i = atOffset r.base j) : i = j := by
  have eq := congrArg BitVec.toNat same
  rw [offset_nat valid hi, offset_nat valid hj] at eq
  omega

theorem within_offset {r : Region} (h : r.Valid) (hi : i < r.size) (hw : i + w ≤ r.size) :
    Within r (atOffset r.base i) w := by
  unfold Within
  rw [offset_nat h hi]
  omega

theorem snapshot_length (read : Address → Byte) (base : Address) (count : Nat) :
    (snapshot read base count).length = count := by simp [snapshot]

theorem snapshot_item (read : Address → Byte) (base : Address) (count : Nat) (i : Nat)
    (hi : i < (snapshot read base count).length) :
    (snapshot read base count)[i] = UInt8.ofBitVec (read (atOffset base i)) := by
  simp [snapshot]

theorem snapshot_split (read : Address → Byte) (base : Address) (a b : Nat) :
    snapshot read base (a + b) =
      snapshot read base a ++ snapshot read (atOffset base a) b := by
  apply List.ext_getElem
  · rw [List.length_append, snapshot_length, snapshot_length, snapshot_length]
  · intro i hi hj
    have top : i < a + b := by simpa only [snapshot_length] using hi
    rw [snapshot_item]
    by_cases first : i < a
    · rw [List.getElem_append_left (by simpa only [snapshot_length] using first), snapshot_item]
    · have k : i - a < b := by omega
      have left : (snapshot read base a).length ≤ i := by simp [snapshot_length]; omega
      rw [List.getElem_append_right left, snapshot_item, snapshot_length, offset_add]
      rw [Nat.add_sub_of_le (show a ≤ i by omega)]

theorem snapshot_eq_of_bytes (a b : Address) (n : Nat) (read read' : Address → Byte)
    (same : ∀ i < n, read (atOffset a i) = read' (atOffset b i)) :
    snapshot read a n = snapshot read' b n := by
  apply List.ext_getElem
  · simp only [snapshot_length]
  · intro i hi _
    rw [snapshot_item, snapshot_item, same i (by simpa only [snapshot_length] using hi)]

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def octets (v : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec ((v >>> (8*i)).setWidth 8)

def fixedWords (server : Bool) : List Word :=
  [24,130,0x2020202020202020,0x2020202020202020,0x2020202020202020,0x2020202020202020,
   0x2020202020202020,0x2020202020202020,0x2020202020202020,0x2020202020202020,
   0x2c332e3120534c54,if server then 0x2072657672657320 else 0x20746e65696c6320,
   0x6369666974726543,0x6669726556657461]

def header (server : Bool) := (fixedWords server).flatMap (octets · 8) ++ [121,0]

theorem header_length (server : Bool) : (header server).length = 114 := by
  cases server <;> rfl

theorem header_matches (server : Bool) :
    header server = littleEndianWord partOffset ++ littleEndianWord liveCount ++
      (List.replicate 64 32 ++
      (if server then "TLS 1.3, server CertificateVerify"
       else "TLS 1.3, client CertificateVerify").toUTF8.data.toList ++ [0]) := by
  cases server <;> decide +kernel

theorem content (role : Word) (d : Vector UInt8 32) :
    littleEndianWord partOffset ++ littleEndianWord liveCount ++
      signedBytes (UInt64.ofBitVec role) d = header (role != 0) ++ d.toList := by
  rw [header_matches]
  have eq : (UInt64.ofBitVec role != 0) = (role != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [UInt64.eq_iff_toBitVec_eq]
  simp only [signedBytes,EthLib.Networking.Quic.Tls.certificateVerifyInput,
    List.data_toByteArray,List.toList_toArray,List.append_assoc,eq]

theorem digest_snapshot {p} (m : Model p) (k : Public) (s : m.State) :
    (digest m k s).toList = snapshot (m.byte s) k.hash 32 := by
  apply List.ext_getElem
  · simp [snapshot]
  · intro i hi hj
    simp [digest,snapshot]

def Writes (a : Address) (bs : List UInt8) (s t : Address → Byte) : Prop :=
  (∀ i (h : i < bs.length), t (atOffset a i) = bs[i].toBitVec) ∧
  ∀ q, (∀ i < bs.length, q ≠ atOffset a i) → t q = s q

theorem Writes.empty {a s} : Writes a [] s s := by
  constructor
  · intro i h; cases h
  · intro _ _; rfl

theorem Writes.one {a v s t} (written : t a = v) (other : ∀ q, q ≠ a → t q = s q) :
    Writes a [UInt8.ofBitVec v] s t := by
  constructor
  · intro i h
    have : i = 0 := by simpa using h
    subst i
    simpa [atOffset] using written
  · intro q h
    apply other
    simpa [atOffset] using h 0 (by simp)

theorem Writes.cat {a b : Address} {x y : List UInt8} {s t u}
    (fst : Writes a x s t) (snd : Writes b y t u) (atNext : b = atOffset a x.length)
    (len : x.length + y.length ≤ 2^64) : Writes a (x ++ y) s u := by
  subst b
  constructor
  · intro i hi
    rw [List.length_append] at hi
    by_cases left : i < x.length
    · rw [List.getElem_append_left left,← fst.1 i left]
      apply snd.2
      intro j hj eq
      rw [offset_add] at eq
      have inj : BitVec.ofNat 64 i = BitVec.ofNat 64 (x.length+j) := by
        unfold atOffset at eq
        bv_omega
      have h := congrArg BitVec.toNat inj
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show x.length+j < 2^64 by omega)] at h
      omega
    · rw [List.getElem_append_right (by omega : x.length ≤ i)]
      have g := snd.1 (i-x.length) (by omega)
      rwa [offset_add,Nat.add_sub_of_le (by omega : x.length ≤ i)] at g
  · intro q h
    rw [List.length_append] at h
    refine (snd.2 q ?_).trans (fst.2 q (fun i hi => h i (by omega)))
    intro i hi
    rw [offset_add]
    exact h _ (by omega)

theorem Writes.snapshot_eq {a x s t} (w : Writes a x s t) :
    snapshot t a x.length = x := by
  apply List.ext_getElem
  · exact snapshot_length _ _ _
  intro i hi hj
  rw [snapshot_item,w.1 _ hj]

theorem Writes.preserve {a x s t} (w : Writes a x s t) (valid : (Region.mk a x.length).Valid)
    (q : Address) (free : ¬ (Region.mk a x.length).Contains q) : t q = s q := by
  apply w.2
  intro i hi eq
  exact free (eq ▸ inside_offset valid hi)

variable {p : Quic.Put24.Contract.Profile}

def contentBytes (k : Public) (read : Address → Byte) : List UInt8 :=
  header k.server ++ snapshot read k.hash 32

theorem content_size (k : Public) (read : Address → Byte) :
    (contentBytes k read).length = 146 := by
  rw [contentBytes,List.length_append,header_length,snapshot_length]

theorem onSuccess {k : Public} {n} (g : Geometry p n k) (ok : requiredSize ≤ k.capacity) :
    154 ≤ k.extent := Nat.le_trans ok g.headerExtent

theorem live_valid {k : Public} {n} (g : Geometry p n k) (ok : requiredSize ≤ k.capacity) :
    (liveOutput k).Valid := by
  have a := onSuccess g ok
  have hv : (Region.mk k.output k.extent).Valid := g.validOutput
  have b := offset_nat hv (by omega : 8 < k.extent)
  change (atOffset k.output 8).toNat + 146 ≤ 2^64
  change k.output.toNat + k.extent ≤ 2^64 at hv
  omega

theorem completed_image {k : Public} {n} {s t : Address → Byte}
    (g : Geometry p n k) (ok : requiredSize ≤ k.capacity)
    (w : Writes (atOffset k.output 8) (contentBytes k s) s t) :
    snapshot t k.output k.extent =
      snapshot s k.output 8 ++ contentBytes k s ++ snapshot s (atOffset k.output 154) (k.extent-154) ∧
    snapshot t (atOffset k.output 8) 146 = contentBytes k s ∧
    ∀ q, ¬ (liveOutput k).Contains q → t q = s q := by
  have a := onSuccess g ok
  have hv : (Region.mk k.output k.extent).Valid := g.validOutput
  have b := offset_nat hv (by omega : 8 < k.extent)
  have same : ∀ q, ¬ (liveOutput k).Contains q → t q = s q := by
    intro q h
    refine w.preserve ?_ q ?_ <;> rw [content_size]
    · exact live_valid g ok
    · exact h
  have outside (i : Nat) (hi : i < k.extent) (no : i < 8 ∨ 154 ≤ i) :
      t (atOffset k.output i) = s (atOffset k.output i) := by
    apply same
    change ¬ ((atOffset k.output 8).toNat ≤ _ ∧ _ < (atOffset k.output 8).toNat + 146)
    rw [offset_nat hv hi]
    omega
  have written := w.snapshot_eq
  rw [content_size] at written
  refine ⟨?_,written,same⟩
  have left := snapshot_eq_of_bytes k.output k.output 8 t s (fun i hi => outside i (by omega) (.inl hi))
  have right := snapshot_eq_of_bytes (atOffset k.output 154) (atOffset k.output 154) (k.extent-154)
    t s (by intro i hi; rw [offset_add]; exact outside _ (by omega) (by omega))
  calc
    _ = snapshot t k.output ((8+146)+(k.extent-154)) := by congr 1; omega
    _ = _ := by rw [snapshot_split,snapshot_split,left,written,right]

theorem oldParts (s : Address → Byte) (a : Address) (n : Nat) (h : 154 ≤ n) :
    (snapshot s a n).take 8 = snapshot s a 8 ∧
    (snapshot s a n).drop 154 = snapshot s (atOffset a 154) (n-154) := by
  constructor
  · have eq := snapshot_split s a 8 (n-8)
    rw [Nat.add_sub_of_le (by omega : 8 ≤ n)] at eq
    rw [eq]
    simpa only [snapshot_length] using
      @List.take_left _ (snapshot s a 8) (snapshot s (atOffset a 8) (n-8))
  · have eq := snapshot_split s a 154 (n-154)
    rw [Nat.add_sub_of_le h] at eq
    rw [eq]
    simpa only [snapshot_length] using
      @List.drop_left _ (snapshot s a 154) (snapshot s (atOffset a 154) (n-154))

def Answer (k : Public) (status : Word) (s t : Address → Byte) : Prop :=
  if k.capacity < requiredSize then status = 1 ∧ t = s
  else status = 0 ∧ Writes (atOffset k.output 8) (contentBytes k s) s t

structure Facts (m : Model p) (l : Load p) (s : m.State) (es : List Access) (t : m.State) : Prop where
  geom : Geometry p m.image.length (m.key l s)
  role : (m.key l s).server = (m.word s (m.key l s).role != 0)
  result : Answer (m.key l s) (m.status t) (m.byte s) (m.byte t)
  frame : m.frame s t
  abi : m.abi l s t
  borrowed : Borrowed p m.image.length (m.key l s) (m.outside s)
  safe : ∀ e ∈ es, Safe p m.image.length (m.key l s) e
  size : es.length ≤ workBound p
  ordinary : ∀ e ∈ es, m.ordinary l.actualEntry e

theorem agreement {m : Model p} {l s es t} (f : Facts m l s es t) :
    Disclosure m (m.key l s) s t ∧ ByteIndependence m (m.key l s) s t ∧
    Rollback m s t ∧ (requiredSize ≤ (m.key l s).capacity → m.status t = 0) := by
  let k := m.key l s
  have h := f.result
  unfold Answer at h
  split at h
  · rename_i short
    obtain ⟨code,mem⟩ := h
    have down := Nat.not_le_of_lt short
    refine ⟨⟨?_,?_,f.frame,?_⟩,fun ok => (down ok).elim,?_,fun ok => (down ok).elim⟩
    · simp only [StatusAgrees,result,reference,short,if_true,code]; rfl
    · simp only [OutputAgrees,result,reference,short,if_true,mem]
    · intro q _; rw [mem]
    · intro _ q; rw [mem]
  · rename_i enough
    have ok := Nat.le_of_not_lt enough
    obtain ⟨code,w⟩ := h
    obtain ⟨total,live,same⟩ := completed_image f.geom ok w
    obtain ⟨head,tail⟩ := oldParts (m.byte s) k.output k.extent (onSuccess f.geom ok)
    have data : littleEndianWord partOffset ++ littleEndianWord liveCount ++
        signedBytes (UInt64.ofBitVec (m.word s k.role)) (digest m k s) = contentBytes k (m.byte s) := by
      rw [content,digest_snapshot,contentBytes,show k.server = _ from f.role]
    refine ⟨⟨?_,?_,f.frame,same⟩,fun _ => live.trans data.symm,?_,fun _ => code⟩
    · simp only [StatusAgrees,result,reference,enough,if_false,code]; rfl
    · unfold OutputAgrees result reference
      rw [if_neg enough]
      dsimp only
      unfold k at head tail
      rw [show requiredSize = 154 by rfl,head,tail,total]
      unfold k at data
      rw [← data]
      simp only [List.append_assoc]
    · intro ne; exact (ne code).elim

theorem completed (m : Model p) (plan : Public → List Access)
    (complete : ∀ l s, m.entry l s → ∃ t,
      m.run l s (plan (m.key l s)) t ∧ Facts m l s (plan (m.key l s)) t)
    (unique : ∀ l s es es' t t', m.run l s es t → m.run l s es' t' → es = es' ∧ t = t') :
    Baseline.Equal (requirements m) := by
  have existsRun : ∀ l s, m.entry l s → ∃ es t, m.run l s es t := by
    intro l s h
    obtain ⟨t,r,_⟩ := complete l s h
    exact ⟨_,t,r⟩
  have allRuns : Across m (Facts m) := by
    intro l s es t hs hr
    obtain ⟨u,r,f⟩ := complete l s hs
    obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ _ r hr
    exact f
  have pair : Pair m Eq := by
    intro l l' s s' es es' t t' hs hs' hr hr' eq
    obtain ⟨u,r,_⟩ := complete l s hs
    obtain ⟨v,r',_⟩ := complete l' s' hs'
    exact (unique _ _ _ _ _ _ hr r).1.trans ((congrArg plan eq).trans (unique _ _ _ _ _ _ r' hr').1)
  have disclosed : Across m fun l s _ t => Disclosure m (m.key l s) s t :=
    fun l s es t h r => (agreement (allRuns l s es t h r)).1
  have rollback : Across m fun _ s _ t => Rollback m s t :=
    fun l s es t h r => (agreement (allRuns l s es t h r)).2.2.1
  have footprint : (requirements m).memoryBounds := fun l s es t h r =>
    ⟨(allRuns l s es t h r).borrowed,(disclosed l s es t h r).2.2,(allRuns l s es t h r).safe⟩
  have interactions := fun l s es t hs hr => (allRuns l s es t hs hr).ordinary
  have bounded := fun l s es t hs hr => (allRuns l s es t hs hr).size
  refine ⟨fun l s es t h r => (disclosed l s es t h r).1,
    fun l s es t h r => (agreement (allRuns l s es t h r)).2.2.2,
    fun l s es t h r => (disclosed l s es t h r).2.1,
    fun l s es t h r => (agreement (allRuns l s es t h r)).2.1,rollback,
    fun l s es t h r => ⟨disclosed l s es t h r,rollback l s es t h r⟩,footprint,
    ⟨footprint,interactions⟩,⟨⟨existsRun,bounded⟩,interactions⟩,
    interactions,interactions,interactions,interactions,interactions,⟨?_,?_⟩,
    ⟨footprint,interactions⟩,interactions,⟨existsRun,bounded⟩,⟨⟨existsRun,bounded⟩,interactions⟩,
    disclosed,pair,pair,?_,disclosed,?_,interactions,⟨rollback,interactions⟩,interactions,interactions⟩
  · intro l
    rw [l.callIdentity,l.entryIdentity,← l.linkedTarget]
    bv_omega
  · exact fun l s es t h r => (allRuns l s es t h r).abi
  all_goals
    intro charge l l' s s' es es' t t' hs hs' hr hr' eq
    rw [pair l l' s s' es es' t t' hs hs' hr hr' eq]

end Quic.CvPut
