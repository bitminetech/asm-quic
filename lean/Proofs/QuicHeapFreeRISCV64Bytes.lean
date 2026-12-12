import Proofs.QuicHeapFreeRISCV64Memory
import Proofs.QuicHeapFreeBaseline
import Proofs.QuicHeapFreeHistory
import Proofs.QuicHeapAllocOutput

noncomputable section
set_option maxHeartbeats 1800000
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Write Heap writes_frame readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Load)

def ptr (p : Buffers) (d : Nat) : Address := p.state + BitVec.ofNat 64 d

theorem ptr_add (p : Buffers) (a b : Nat) : ptr p a + BitVec.ofNat 64 b = ptr p (a+b) := by
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem bytes_mem_congr {a : Invocation} {s t : RAMMachine} (h : s.mem = t.mem) :
    bytes a s = bytes a t := by
  funext q
  simp only [bytes, mappedBytesView, mappedRead, h]

theorem state_fits {p : Buffers} (l : Leases p imageBytes.length 0) {d w : Nat}
    (fit : d+w ≤ p.extent) (pos : 0 < w) : inside p.stateRegion (ptr p d) w :=
  inside_offset (l.valid p.stateRegion (by simp)) fit pos

theorem state_align {p : Buffers} (l : Leases p imageBytes.length 0) {d w : Nat}
    (fit : d+w ≤ p.extent) (pos : 0 < w) (aligned : d % 8 = 0) :
    (ptr p d).toNat % 8 = 0 := by
  rw [show (ptr p d).toNat = p.state.toNat+d from offset_nat (l.valid p.stateRegion (by simp)) fit pos]
  have base := l.aligned p.state (by simp)
  omega

theorem state_read8 {p : Buffers} (l : Leases p imageBytes.length 0) {d : Nat}
    (fit : d+8 ≤ p.extent) (aligned : d % 8 = 0) : siteRead p (ptr p d) 8 :=
  ⟨Or.inr rfl, state_align l fit (by decide) aligned, Or.inl (state_fits l fit (by decide))⟩

theorem state_read4 {p : Buffers} (l : Leases p imageBytes.length 0) {d : Nat}
    (fit : d+4 ≤ p.extent) (aligned : d % 4 = 0) : siteRead p (ptr p d) 4 := by
  refine ⟨Or.inl rfl, ?_, Or.inl (state_fits l fit (by decide))⟩
  rw [show (ptr p d).toNat = p.state.toNat+d from offset_nat (l.valid p.stateRegion (by simp)) fit (by decide)]
  have base := l.aligned p.state (by simp)
  omega

theorem state_write8 {p : Buffers} (l : Leases p imageBytes.length 0) {d : Nat}
    (fit : d+8 ≤ p.extent) (aligned : d % 8 = 0) : siteWrite p (ptr p d) 8 :=
  ⟨Or.inr ⟨rfl, state_align l fit (by decide) aligned⟩, state_fits l fit (by decide)⟩

theorem state_write4 {p : Buffers} (l : Leases p imageBytes.length 0) {d : Nat}
    (fit : d+4 ≤ p.extent) (aligned : d % 4 = 0) : siteWrite p (ptr p d) 4 :=
  ⟨Or.inl ⟨rfl, (state_read4 l fit aligned).2.1⟩, state_fits l fit (by decide)⟩

private theorem patch_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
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

theorem patch_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (s : RAMMachine) (base w : Nat) (small : w ≤ 8)
    (data : BitVec (8 * w)) (fit : base + w ≤ 2^64)
    (access : siteWrite (buffers load.actualEntry a) (BitVec.ofNat 64 base) w) (q : Nat) :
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
    rw [if_pos bound, ← eq, e.writeLinear _ _ access _ idx, patch_byte _ _ _ _ small _ idx]
    rfl
  · rw [if_neg inside]
    unfold bytes mappedBytesView mappedRead
    by_cases bound : q < 2^64
    · rw [if_pos bound, if_pos bound, patch_outside]
      intro i hi eq
      rw [← e.writeLinear _ _ access _ hi] at eq
      have hit := e.physicalInjective _ _ _ access _ hi (BitVec.eq_of_toNat_eq eq.symm)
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

theorem state_word {a : Invocation} {s : RAMMachine} {p : Buffers} {d w : Nat}
    (l : Leases p imageBytes.length 0) (fit : d+w ≤ p.extent) (pos : 0 < w) :
    (mappedBytes (mapping a s) (ptr p d) w).toNat = readLE (stateBytes (bytes a s) p) d w := by
  have valid := l.valid p.stateRegion (by simp)
  have adr : (ptr p d).toNat = p.state.toNat+d := offset_nat valid fit pos
  rw [mapped_readLE _ _ _ _ (by rw [adr]; change p.state.toNat+p.extent ≤ _ at valid; omega), adr]
  simp [readLE, stateBytes, Nat.add_assoc]

private def allocBuffers (p : Buffers) : Quic.HeapAlloc.Registered.Buffers :=
  ⟨p.entry, p.state, p.offset, p.offset, p.stack, p.continuation, p.extent⟩

def relocate (p : Buffers) (w : Write) : Write :=
  {w with offset := p.state.toNat + w.offset}

def absoluteWrites (p : Buffers) (ws : List Write) (mem : Bytes) : Bytes :=
  applyWrites (ws.map (relocate p)) mem

theorem restrict_absolute (p : Buffers) (ws : List Write) (mem : Bytes) :
    stateBytes (absoluteWrites p ws mem) p = applyWrites ws (stateBytes mem p) :=
  Quic.HeapAlloc.Registered.relocate_writes mem (allocBuffers p) ws

theorem absolute_result {p : Buffers} {mem : Bytes} (heap : Heap (stateBytes mem p) p.extent) :
    absoluteWrites p (writes heap (offsetWord mem p)) mem = outputBytes mem p heap := by
  funext address
  unfold outputBytes
  split
  · rename_i inside
    have atState := congrFun (restrict_absolute p (writes heap (offsetWord mem p)) mem)
      (address-p.state.toNat)
    unfold stateBytes at atState
    rwa [Nat.add_sub_of_le inside.1] at atState
  · rename_i outside
    unfold absoluteWrites applyWrites
    apply writes_frame
    intro w member
    obtain ⟨rel, effect, rfl⟩ := List.mem_map.mp member
    have fits := writes_fit heap rel effect
    dsimp only [relocate]
    omega

theorem absolute_append (p : Buffers) (first rest : List Write) (m : Bytes) :
    absoluteWrites p (first ++ rest) m = absoluteWrites p rest (absoluteWrites p first m) := by
  simp [absoluteWrites, applyWrites, List.foldl_append]


theorem mapped_store {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {d w value : Nat}
    (e : LoadedEntry load a) (fit : d+w ≤ a.extent) (pos : 0 < w) (small : w ≤ 8)
    (word : value < 2^(8*w)) (ok : siteWrite (buffers load.actualEntry a) (ptr (buffers load.actualEntry a) d) w) :
    let p := buffers load.actualEntry a
    bytes a (patch s (a.physical (ptr p d)) w (BitVec.ofNat (8*w) value)) =
      absoluteWrites p [⟨d,w,value⟩] (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  change d+w ≤ p.extent at fit
  have valid := e.leases.valid p.stateRegion (by simp [p])
  have addr : (ptr p d).toNat = p.state.toNat+d := offset_nat valid fit pos
  have wordAddr : ptr p d = BitVec.ofNat 64 (p.state.toNat+d) := by
    rw [← addr, BitVec.ofNat_toNat]
    rfl
  have bound : p.state.toNat+d+w ≤ 2^64 := by change p.state.toNat+p.extent ≤ _ at valid; omega
  funext q
  change bytes a (patch s (a.physical (ptr p d)) w (BitVec.ofNat (8*w) value)) q =
    (⟨p.state.toNat+d,w,value⟩ : Write).apply (bytes a s) q
  rw [wordAddr]
  rw [patch_bytes e s _ w small _ bound (wordAddr ▸ ok)]
  unfold Write.apply
  split
  · rename_i inside
    have x := toLE_shift w (8*w) (BitVec.ofNat (8*w) value) (q-(p.state.toNat+d)) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt word] at x
    exact x.symm
  · rfl

end Quic.HeapFree.RISCV64
