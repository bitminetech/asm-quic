import Proofs.QuicDeriveKeysRISCV64Ready
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}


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

theorem zeros (e : Entry p base s perm) (ok : writeAt s a 4) (t : RAMMachine) (pc : Address) :
    Quic.ExpandLabel.collect (view p (store p t pc a 4 0)).byteAt a 4 = [0,0,0,0] := by
  let read := (view p (store p t pc a 4 0)).byteAt
  have byte (i : Nat) (hi : i < 4) : UInt8.ofBitVec (read (atByte a i)) = 0 := by
    change UInt8.ofBitVec (((patch (stage t pc) (p.physical a) 4 0).mem[
      (p.physical (offset a i)).toNat]?).getD 0) = 0
    rw [e.contiguous _ _ ok i hi,offset,patch_byte _ _ _ _ (by decide) _ hi]
    simp
  change [UInt8.ofBitVec (read (atByte a 0)),UInt8.ofBitVec (read (atByte a 1)),
    UInt8.ofBitVec (read (atByte a 2)),UInt8.ofBitVec (read (atByte a 3))] = _
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

def padLog (base dst : Address) : List Event :=
  [⟨offset base 82,fetchWidth (offset base 82) 82,[(.write,dst+28,4)]⟩]

theorem padPath (e : Entry p base s perm) (h : Returned p base s t .iv done) (len : done.length = 28) :
    ∃ u, Path base t (padLog base (dstPtr s)) u ∧ Held p base s u (done ++ [0,0,0,0]) ∧
      At p base s u 86 := by
  have ok : writeAt s (dstPtr s+28) 4 := .inr ⟨rfl,rfl⟩
  have start : At p base s t 82 := h.pos
  obtain ⟨path,loc⟩ := start.store4 e h.dst (zero t) (.inr (valid 18 (by decide))) (.inl rfl)
    28 site82 rfl ok e.dstAligned
  let u := store p t (offset base 86) (dstPtr s+28) 4 0
  have event : [observe (offset base 82) 82 t] = padLog base (dstPtr s) := by
    rw [← reg18 h.dst];rfl
  rw [event] at path
  have pad : Padded (pointers base s) (view p t).byteAt (view p u).byteAt := by
    refine ⟨zeros e ok t _,?_⟩
    intro a ha
    have fit : (dstPtr s).toNat + 48 ≤ 2^64 := e.inputs.output.bound
    have bound : (atByte (dstPtr s) 28).toNat + 4 ≤ 2^64 := by
      rw [pos fit (by decide)]
      omega
    apply outside e ok
    intro i hi eq
    apply ha
    rw [eq]
    exact Quic.HkdfExtract.inside bound hi
  refine ⟨u,path,⟨h.sp.stored,h.src.stored,h.dst.stored,?_,?_,h.progress.pad e.inputs len pad⟩,loc⟩
  · apply Native.initialized_put
    intro r hr hn hs
    rw [patch_regs]
    exact Native.initialized_put h.init .nextPC _ r hr hn hs
  · intro i hi
    refine Eq.trans ?_ (h.slots i hi)
    apply mapped_agrees
    intro j hj
    apply outside e ok
    intro l hl eq
    rw [slot,addOffset] at eq
    apply e.expandSep (8 * i+j) (by omega)
    rw [eq]
    refine .inr ⟨28+l,by omega,?_⟩
    rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl

end Quic.DeriveKeys.RISCV64
