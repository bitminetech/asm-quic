import Proofs.QuicStreamDropView
import Proofs.QuicRefAckedRISCV64Ops

noncomputable section
namespace Quic.RefAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered
open Quic.StreamDrop (read_write_eq readLE_agree)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

def bytes (a : Invocation) := mappedBytesView a.physical

def written (m : Bytes) (v value : Address) := (Write.mk v.toNat 8 value.toNat).apply m
def wordAt (m : Bytes) (v : Address) := BitVec.ofNat 64 (readLE m v.toNat 8)
def ptr (p : Buffers) (d : Nat) := p.state + BitVec.ofNat 64 d
def frame (p : Buffers) := p.sp - 112
def slot (p : Buffers) (d : Nat) := frame p + BitVec.ofNat 64 d

variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}

theorem bytes_mem_congr {a : Invocation} {s t : RAMMachine} (h : s.mem = t.mem) :
    bytes a s = bytes a t := by
  unfold bytes mappedBytesView mappedRead
  rw [h]

private theorem patch_data_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
    (small : w ≤ 8) (i : Nat) (hi : i < w) :
    (patch s v w data).mem[(v + BitVec.ofNat 64 i).toNat]? =
      some ((data >>> (8 * i)).setWidth 8) := by
  let step := fun m j => patchRAM m (v + BitVec.ofNat 64 j) ((data >>> (8 * j)).setWidth 8)
  let q := (v + BitVec.ofNat 64 i).toNat
  have apart (j : Nat) (hj : j < w) (neq : i ≠ j) : q ≠ (v + BitVec.ofNat 64 j).toNat := by
    intro eq
    unfold q at eq
    have jl : j < 2^64 := by omega
    have il : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at eq
    have bound := v.isLt
    omega
  have keep (xs : List Nat) (m : RAMMachine) (h : ∀ j ∈ xs, j < w ∧ i ≠ j) :
      (xs.foldl step m).mem[q]? = m.mem[q]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))]
      obtain ⟨lim, ne⟩ := h j (by simp)
      exact patchRAM_outside _ _ _ _ (apart j lim ne)
  have loop (xs : List Nat) (m : RAMMachine) (nd : xs.Nodup)
      (h : ∀ j ∈ xs, j < w) (hit : i ∈ xs) :
      (xs.foldl step m).mem[q]? = some ((data >>> (8 * i)).setWidth 8) := by
    induction xs generalizing m with
    | nil => simp at hit
    | cons j xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hit with rfl | tail
      · rw [keep _ _ (fun k hk => ⟨h k (List.mem_cons_of_mem i hk), fun eq =>
            (List.nodup_cons.mp nd).1 (eq ▸ hk)⟩)]
        exact patchRAM_at _ _ _
      · exact ih _ (List.nodup_cons.mp nd).2 (fun k hk => h k (List.mem_cons_of_mem j hk)) tail
  exact loop _ _ List.nodup_range (fun j hj => List.mem_range.mp hj) (List.mem_range.mpr hi)

theorem patch_data_bytes {a : Invocation} {load : Load .linuxRV} (e : Loaded load a)
    (s : RAMMachine) (base w : Nat) (small : w ≤ 8)
    (data : BitVec (8 * w)) (fit : base + w ≤ 2^64)
    (access : canWrite (buffers a) (BitVec.ofNat 64 base) w) (q : Nat) :
    bytes a (patch s (a.physical (BitVec.ofNat 64 base)) w data) q =
      if base ≤ q ∧ q < base + w then UInt8.ofBitVec ((data >>> (8 * (q - base))).setWidth 8)
      else bytes a s q := by
  by_cases inside : base ≤ q ∧ q < base + w
  · rw [if_pos inside]
    have bound : q < 2^64 := by omega
    have idx : q - base < w := by omega
    have eq : BitVec.ofNat 64 base + BitVec.ofNat 64 (q - base) = BitVec.ofNat 64 q := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le inside.1]
    unfold bytes mappedBytesView mappedRead
    rw [if_pos bound, ← eq, e.writeLinear _ _ access _ idx, patch_data_byte _ _ _ _ small _ idx]
    rfl
  · rw [if_neg inside]
    unfold bytes mappedBytesView mappedRead
    by_cases bound : q < 2^64
    · rw [if_pos bound, if_pos bound, patch_outside]
      intro i hi eq
      rw [← e.writeLinear _ _ access _ hi] at eq
      have hit := e.writeInjective _ _ _ access _ hi (BitVec.eq_of_toNat_eq eq.symm)
      rw [← BitVec.ofNat_add] at hit
      have nat := congrArg BitVec.toNat hit
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + i < 2^64),
        Nat.mod_eq_of_lt bound] at nat
      omega
    · rw [if_neg bound, if_neg bound]

theorem toLE_shift (w bits : Nat) (v : BitVec bits) (j : Nat) (h : j < w) :
    (EthLib.Base.ByteOrder.toLE w v.toNat).getD j 0 =
      UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

private theorem readLE_succ (mem : Bytes) (a n : Nat) :
    readLE mem a (n+1) = (mem a).toNat + 256 * readLE mem (a+1) n := by
  simp only [readLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have h : (fun (j : Fin n) => mem (a + (j.val+1))) = (fun j => mem (a+1+j.val)) := by
    funext j
    congr 1
    omega
  rw [h]


theorem mapped_readLE (a : Invocation) (s : RAMMachine) (v : Address) (n : Nat)
    (bound : v.toNat+n ≤ 2^64) :
    (mappedBytes (mapping a s) v n).toNat = readLE (bytes a s) v.toNat n := by
  induction n generalizing v with
  | zero => simp [mappedBytes, readLE, EthLib.Base.ByteOrder.ofLE]
  | succ n ih =>
    have byte : (bytes a s v.toNat).toNat = ((mapping a s).byteAt v).toNat := by
      unfold bytes mappedBytesView
      rw [if_pos v.isLt, BitVec.ofNat_toNat]
      rfl
    rw [readLE_succ, byte]
    cases n with
    | zero =>
      simp [mappedBytes, readLE, EthLib.Base.ByteOrder.ofLE]
    | succ n =>
      have next : (v+1#64).toNat = v.toNat+1 := by
        have fits : v.toNat+1 < 2^64 := by omega
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      have tail := ih (v+1#64) (by rw [next]; omega)
      rw [next] at tail
      simp only [mappedBytes, BitVec.toNat_append]
      rw [← Nat.shiftLeft_add_eq_or_of_lt ((mapping a s).byteAt v).isLt, Nat.shiftLeft_eq, tail]
      omega


theorem mappedWord {v : Address} (fit : v.toNat+8 ≤ 2^64) (mem : bytes a s = m) :
    mappedBytes (mapping a s) v 8 = wordAt m v := by
  rw [← mem,wordAt,← mapped_readLE _ _ _ _ fit]
  simp

theorem storeBytes (e : Loaded l a) {v : Address} (fit : v.toNat+8 ≤ 2^64)
    (scope : canWrite (buffers a) v 8) (off : Nat) (value : Address) (mem : bytes a s = m) :
    bytes a (storeStep l.actualEntry off s (a.physical v) 8 (value.setWidth (8*8))) =
      written m v value := by
  have stageMem : bytes a (stage l.actualEntry off s) = m :=
    (bytes_mem_congr (a := a) (s := stage l.actualEntry off s) (t := s) rfl).trans mem
  funext q
  have eq := patch_data_bytes e (stage l.actualEntry off s) v.toNat 8 (by decide) value fit
    (by rwa [BitVec.ofNat_toNat]) q
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,stageMem] at eq
  change bytes a (patch (stage l.actualEntry off s) (a.physical v) 8 (value.setWidth 64)) q = _
  rw [BitVec.setWidth_eq,eq]
  unfold written Write.apply
  dsimp only
  split
  · rename_i hit; exact (toLE_shift 8 64 value _ (by omega)).symm
  · rfl

theorem wordWritten (m : Bytes) (v w : Address) : wordAt (written m v w) v = w := by
  have eq := read_write_eq m ⟨v.toNat,8,w.toNat⟩
  change readLE (written m v w) v.toNat 8 = w.toNat % 2^64 at eq
  rw [wordAt,eq,Nat.mod_eq_of_lt w.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem wordPreserved (m : Bytes) (v w x : Address)
    (apart : v.toNat+8 ≤ x.toNat ∨ x.toNat+8 ≤ v.toNat) :
    wordAt (written m v w) x = wordAt m x := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  unfold written Write.apply
  dsimp only
  rw [if_neg (by omega)]

theorem stateFit (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ p.extent) :
    inside p.ram (ptr p d) 8 ∧ (ptr p d).toNat = p.state.toNat+d ∧
    (ptr p d).toNat+8 ≤ 2^64 := by
  have val := geo.stateValid
  have eq : (ptr p d).toNat = p.state.toNat+d := offset_nat val fit (by decide : 0 < 8)
  exact ⟨inside_offset val fit (by decide),eq,by change p.state.toNat+p.extent ≤ _ at val; omega⟩

theorem stateScope (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ p.extent) (align : d%8 = 0) :
    canRead p (ptr p d) 8 ∧ canWrite p (ptr p d) 8 := by
  obtain ⟨region,eq,_⟩ := stateFit geo fit
  have div : (ptr p d).toNat % 8 = 0 := by have h := geo.aligned.1; omega
  exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)),div,Or.inl region⟩,Or.inr (Or.inr rfl),div,Or.inl region⟩


theorem frameNat (geo : Geometry .linuxRV p) : (frame p).toNat = p.sp.toNat-112 :=
  geo.frame_nat

theorem stackFit (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 112) :
    inside (p.stackWrite .linuxRV) (slot p d) 8 ∧ (slot p d).toNat = (frame p).toNat+d ∧
    (slot p d).toNat+8 ≤ 2^64 := by
  have val := geo.frame_valid
  have eq : (slot p d).toNat = (frame p).toNat+d := offset_nat val fit (by decide : 0 < 8)
  exact ⟨geo.in_frame fit (by decide),eq,by change (frame p).toNat+112 ≤ _ at val; omega⟩

theorem stackScope (e : Loaded l a) (d : Nat) (fit : d+8 ≤ 112) (align : d%8 = 0) :
    let p := buffers a
    canRead p (slot p d) 8 ∧ canWrite p (slot p d) 8 := by
  obtain ⟨region,eq,_⟩ := stackFit e.geometry fit
  have div : (slot (buffers a) d).toNat % 8 = 0 := by
    rw [eq]
    have h : (frame (buffers a)).toNat % 16 = 0 := e.geometry.frame_align e.stackAligned
    omega
  exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)),div,Or.inr (Or.inr (e.geometry.stack_read region))⟩,
    Or.inr (Or.inr rfl),div,Or.inr region⟩

def arena (a : Invocation) (s : RAMMachine) := stateBytes (bytes a s) (buffers a)
def input (a : Invocation) := refOffset (bytes a a.initial) (buffers a)

theorem mapReg (s : RAMMachine) (q : Register) [Inhabited (RegisterType q)]
    (present : (s.regs.get? q).isSome) : s.regs.get? q = some (reg s q) := by
  unfold reg
  cases h : s.regs.get? q <;> simp_all

theorem width_bound (pc : Address) (i : Nat) :
    0 < fetchWidth pc i ∧ fetchWidth pc i ≤ 4 := by
  unfold fetchWidth
  split <;> decide

def event (p : Buffers) (i : Nat) (data : List (Quic.HeapFree.Registered.Access × Address × Nat) := []) : Event :=
  ⟨address p.entry i,fetchWidth (address p.entry i) i,data⟩


theorem stateWord (geo : Geometry .linuxRV p) (m : Bytes) {d : Nat} (fit : d+8 ≤ p.extent) :
    wordAt m (ptr p d) = BitVec.ofNat 64 (readLE (stateBytes m p) d 8) := by
  rw [wordAt,(stateFit geo fit).2.1]
  simp [readLE,stateBytes,Nat.add_assoc]

theorem arenaStore (geo : Geometry .linuxRV p) (m : Bytes) {d : Nat} (fit : d+8 ≤ p.extent)
    {n : Nat} (bound : n < 2^64) :
    stateBytes (written m (ptr p d) (BitVec.ofNat 64 n)) p =
      (Write.mk d 8 n).apply (stateBytes m p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
  rw [written,(stateFit geo fit).2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact Quic.HeapAlloc.Registered.relocate_writes m q [⟨d,8,n⟩]

end Quic.RefAcked.RISCV64
