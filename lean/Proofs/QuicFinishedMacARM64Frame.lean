import Proofs.QuicMessageHashARM64Keep
import Proofs.QuicHkdfExtractDelta
import Expected.QuicFinishedMacARM64Stable
import Proofs.QuicFinishedMacARM64Fetch
import Proofs.QuicFinishedMacARM64Scalar
namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {os : OS} {base a p : Address} {s t u : State}



open Quic.TPWrite.ARM64.Access (Retained keep store64)
open Quic.MessageHash.ARM64 (writable)
variable {m l : Memory} {i j k n off : Nat} {v : State}

theorem Path.trans {w : Bool} {xs ys} (h : Path w base s xs t) (g : Path w base t ys u) :
    Path w base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc live decoded _ ih => exact .next site pc live decoded (ih g)

theorem one {w : Bool} {k : Nat} {i : Instr} (code : HasImage w base s.mem) (site : k < 77)
    (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
    (d : Arm64.decode (words w)[k]! = some i) (step : (program w base).evalInst i s = t) :
    Path w base s [observe base k s] t := by
  rw [← step]
  refine .next site pc live ?_ (.done _)
  rw [pc]
  exact code.fetched site d

theorem minusNat (a : Address) (i : Nat) (lo : i ≤ a.toNat) :
    (a - BitVec.ofNat 64 i).toNat = a.toNat-i := by
  have eq : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (show (BitVec.ofNat 64 i).toNat ≤ a.toNat by rw [eq];exact lo),eq]

theorem offsetNat (a : Address) (i : Nat) (hi : a.toNat+i < 2^64) :
    (offset a i).toNat = a.toNat+i := by
  rw [offset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt hi]

theorem spMod (e : Entry os base s) : s.sp.toNat % 16 = 0 := by
  have h : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp e.aligned
  have lo := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at lo
  exact (Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4).symm.trans lo

theorem aligned {t : State} (h : t.sp.toNat % 16 = 0) : t.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod t.sp.toNat 4).trans h

theorem stackNat (e : Entry os base s) : (stack s).toNat = s.sp.toNat - 112 := by
  have lo := e.room
  unfold stack
  rw [BitVec.toNat_sub_of_le (show (112 : Address).toNat ≤ s.sp.toNat from (show 112 ≤ s.sp.toNat by omega))]
  rfl

theorem slotNat (e : Entry os base s) {i : Nat} (fit : i < 112) :
    (offset (stack s) i).toNat = s.sp.toNat - 112 + i := by
  have := e.room
  have := s.sp.isLt
  unfold offset
  rw [BitVec.toNat_add,stackNat e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem slotBusy (e : Entry os base s) {i : Nat} (fit : i < 112) :
    ¬ stackFree s (offset (stack s) i) := by
  unfold stackFree
  rw [slotNat e fit]
  have := e.room
  omega

theorem keptImage (e : Entry os base s) {m : Memory}
    (frame : ∀ p, free s p → m.cells p = s.mem.cells p) :
    HasImage (win os) base m := by
  intro i
  have fit : i.val < 77 := by simpa only [length] using i.isLt
  obtain ⟨al,exec,read⟩ := e.code i
  have same (j : Nat) (hj : j < 4) :
      m.cells (offset base (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset base (4*i.val) + BitVec.ofNat 64 j) := by
    rw [show offset base (4*i.val) + BitVec.ofNat 64 j = offset base (4*i.val+j) from plus _ _ _]
    have ok := e.codeFree (4*i.val+j) (by omega)
    exact frame _ ok
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  unfold Memory.canExec at *
  unfold offset at same
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec



theorem Entry.writeStack (e : Entry os base s) (i : Nat) (fit : i < 14) :
    s.mem.canWrite (slotAddr (stack s) i) 8 = true := by
  have grant := e.stackWrite (1680 + 8 * i) 8 (by omega)
  rw [show offset (s.sp-1792) (1680 + 8 * i) = slotAddr (stack s) i by
    simp only [offset,slotAddr,stack,BitVec.ofNat_add,← BitVec.add_assoc]
    rw [show s.sp-1792 + BitVec.ofNat 64 1680 = s.sp-112 by bv_omega]] at grant
  exact grant

theorem savedEq (s : State) (n : Nat) (h : n ≤ 6) : saves s n = savedMemory s (stack s) n := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem savedAway (s : State) (n : Nat) (fit : n ≤ 6) {a : Address}
    (sep : ∀ i < 112, a ≠ offset (stack s) i) : (saves s n).cells a = s.mem.cells a := by
  rw [savedEq s n fit]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [savedMemory,write64_outside,write64_outside]
    · exact ih (by omega)
    all_goals
      intro i hi
      unfold slot
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact sep _ (by omega)

theorem Stable.clearRead (h : Stable s m) (e : Entry os base s)
    (hp : free s a) : m.cells a = s.mem.cells a := by
  refine (h.frame _ (.inl hp)).trans (savedAway s 6 (by decide) ?_)
  rintro i hi rfl
  exact slotBusy e (by omega) hp.1

theorem Stable.code (h : Stable s m) (e : Entry os base s) : HasImage (win os) base m :=
  keptImage e (fun _ hp => h.clearRead e hp)

theorem stackAlign (e : Entry os base s) (sp : t.sp = stack s) : t.spAligned = true := by
  apply aligned
  rw [sp,stackNat e]
  have := e.room
  have := spMod e;omega

theorem Path.keeps {w : Bool} {log} (h : Path w base s log t) : Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @next k i s t tail _ _ _ _ _ ih =>
    exact Quic.StreamAdvance.ARM64.MemoryFrame.trans (Quic.TPWrite.ARM64.Access.instruction s i) ih

end Quic.FinishedMac.ARM64
