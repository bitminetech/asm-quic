import Proofs.QuicUnprotectRISCV64Fetch
import Proofs.QuicUnprotectRISCV64Memory

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {off n k j i : Nat} {op : instruction} {v x y : Address}

def set (t : RAMMachine) (next : Address) (k : Nat) (v : Address) :=
  put (put (stage t next) (xreg k) (word k v)) .PC next

def store (p : Placement) (t : RAMMachine) (next a : Address) (n : Nat) (v : BitVec (8*n)) :=
  put (patch (stage t next) (p.physical a) n v) .PC next

theorem stageFrame (h : At p base s t off) (a : Address) :
    Frame s (stage t a) (writes p s) := frame_put h.frame .nextPC a rfl

theorem noPC (n : Nat) : xreg n ≠ .PC := by unfold xreg; split <;> decide
theorem noNext (n : Nat) : xreg n ≠ .nextPC := by unfold xreg; split <;> decide

theorem wrote (t : RAMMachine) (next : Address) (k : Nat) (v : Address) (nz : k ≠ 0) :
    HasWord (set t next k v) k v := by
  simp only [HasWord,if_neg nz,set,read_put_other _ _ _ _ (noPC k),read_put]

theorem HasWord.keep (h : HasWord t k x) {next : Address} (diff : xreg k ≠ xreg j) :
    HasWord (set t next j v) k x := by
  simpa only [HasWord,set,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h

theorem patch_regs (s : RAMMachine) (p : Address) (w : Nat) (v : BitVec (8*w)) :
    (patch s p w v).regs = s.regs := by
  have eq (xs : List Nat) (m : RAMMachine) :
      (xs.foldl (fun q i => patchRAM q (p+BitVec.ofNat 64 i)
        ((v >>> (8 * i)).setWidth 8)) m).regs = m.regs := by
    induction xs generalizing m with
    | nil => rfl
    | cons j rest ih => exact ih (patchRAM m _ _)
  exact eq _ _


theorem HasWord.stored (h : HasWord t k x) {next : Address} {d : BitVec (8*n)} :
    HasWord (store p t next a n d) k x := by
  simpa only [HasWord,store,stage,read_put_other _ _ _ _ (noPC k),patch_regs,
    read_put_other _ _ _ _ (noNext k)] using h

theorem At.setReg (h : At p base s t off) (e : Entry p base s perm) (site : Certified off n op)
    (k : Nat) (v : Address)
    (run : let m := stage t (offset base (off+n))
           (perform op).run m = .ok (.Retire_Success ()) (put m (xreg k) (word k v))) :
    let u := set t (offset base (off+n)) k v
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  let next := offset base (off+n)
  have pc : (put (stage t next) (xreg k) (word k v)).regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (Ne.symm (noNext k))).trans (read_put _ _ _)
  exact ⟨h.one e site _ run pc,read_put _ _ _,
    frame_put (frame_put (stageFrame h _) _ _ (volatileX k)) .PC _ rfl⟩

theorem patch_outside (s : RAMMachine) (physical : Address) (w : Nat) (v : BitVec (8*w)) (index : Nat)
    (outside : ∀ i, i < w → index ≠ (physical+BitVec.ofNat 64 i).toNat) :
    (patch s physical w v).mem[index]? = s.mem[index]? := by
  have loop (xs : List Nat) (m : RAMMachine)
      (h : ∀ i ∈ xs, index ≠ (physical+BitVec.ofNat 64 i).toNat) :
      (xs.foldl (fun q i => patchRAM q (physical+BitVec.ofNat 64 i)
        ((v >>> (8 * i)).setWidth 8)) m).mem[index]? = m.mem[index]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))]
      exact patchRAM_outside _ _ _ _ (h i (by simp))
  exact loop _ _ (fun i hi => outside i (List.mem_range.mp hi))


theorem written {off' : Nat} {next : Address} (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried {off' : Nat} {next : Address} (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) : HasWord (set t next k v) j x := h.keep ne

theorem writeScoped (p : Placement) (ok : writeAt p s a n) (hi : i < n) :
    writes p s (p.physical (offset a i)).toNat := by
  rcases ok with ok | ok | ok
  case inr.inl =>
    obtain ⟨_,j,fit,rfl,_⟩ := ok
    unfold offset at *
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inr (.inl ⟨j + i,by omega,rfl⟩)
  case inr.inr =>
    obtain ⟨_,j,fit,rfl,_⟩ := ok
    unfold offset at *
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inr (.inr ⟨j + i,by omega,rfl⟩)
  obtain ⟨_,j,fit,rfl,_⟩ := ok
  refine .inl ⟨1696+j+ i,by omega,?_⟩
  apply congrArg (fun v => (p.physical v).toNat)
  have start : offset (bottom s) 1696 = stack s := by unfold offset bottom stack; bv_omega
  change offset (bottom s) (1696+j+ i) = offset (offset (stack s) j) i
  rw [← addOffset,← addOffset,start];rfl

theorem At.store (h : At p base s t off) (e : Entry p base s perm) (site : Certified off n op)
    (ok : writeAt p s a k) (d : BitVec (8*k))
    (run : let m := stage t (offset base (off+n))
           (perform op).run m = .ok (.Retire_Success ()) (patch m (p.physical a) k d)) :
    let u := store p t (offset base (off+n)) a k d
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  let next := offset base (off+n)
  let m := stage t next
  have pc : (patch m (p.physical a) k d).regs.get? .nextPC = some next := by
    rw [patch_regs]; exact read_put _ _ _
  have change : Frame m (patch m (p.physical a) k d) (writes p s) := by
    refine ⟨?_,?_⟩
    · have aux (xs : List Nat) (z : RAMMachine) :
          Kept z (xs.foldl (fun q i => patchRAM q (p.physical a + BitVec.ofNat 64 i)
            ((d >>> (8 * i)).setWidth 8)) z) := by
        induction xs generalizing z with
        | nil => exact Kept.refl _
        | cons i rest ih => exact Kept.trans (t:=patchRAM z (p.physical a + BitVec.ofNat 64 i)
            ((d >>> (8 * i)).setWidth 8)) ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,RetainsRAM.patchByte _ _ _⟩ (ih _)
      exact aux _ _
    · intro idx sep
      apply patch_outside
      intro i hi eq
      have own := writeScoped p ok hi
      rw [e.contiguous a k ok i hi] at own
      exact sep (eq.symm ▸ own)
  exact ⟨h.one e site _ run pc,read_put _ _ _,frame_put (frame_trans (stageFrame h _) change) .PC _ rfl⟩

end Quic.Unprotect.RISCV64
