import Proofs.QuicMessageHashMemory
import Proofs.QuicMaybeKeyUpdateFinish
import Proofs.QuicTlsHashARM64Registered
import Expected.QuicMaybeKeyUpdateARM64Entry
import Proofs.QuicMaybeKeyUpdateARM64Scalar
namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash
open Quic.KeyUpdate (writable)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


theorem Path.trans {xs ys} (h : Path base s xs t) (g : Path base t ys u) :
    Path base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc live decoded _ ih => exact .next site pc live decoded (ih g)

theorem one {k : Nat} {i : Instr} (code : HasImage base s.mem) (site : k < 43)
    (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
    (d : Arm64.decode words[k]! = some i) (step : (program base).evalInst i s = t) :
    Path base s [observe base k s] t := by
  have fit : k < words.length := site
  obtain ⟨aligned, executable, word⟩ := code ⟨k,fit⟩
  rw [getElem!_pos words k fit] at d
  rw [← step]
  refine .next site pc live ?_ (.done _)
  rw [pc]
  unfold Program.fetchMem offset
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, d]
  rfl

theorem stackNat (e : Entry base s) : (stack s).toNat = s.sp.toNat - 96 := by
  have lo := e.room
  unfold stack
  rw [BitVec.toNat_sub_of_le (show (96 : Address).toNat ≤ s.sp.toNat from (show 96 ≤ s.sp.toNat by omega))]
  rfl

theorem Entry.innerAligned (e : Entry base s) : stack s &&& 15#64 = 0#64 := by
  have h : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using e.aligned
  have aligned := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at aligned
  change s.sp.toNat &&& (2^4-1) = 0 at aligned
  rw [Nat.and_two_pow_sub_one_eq_mod] at aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,stackNat e]
  change (s.sp.toNat-96) &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := e.room
  omega

#print axioms Entry.innerAligned

theorem slotNat (e : Entry base s) {i : Nat} (fit : i < 96) :
    (offset (stack s) i).toNat = s.sp.toNat - 96 + i := by
  have := e.room
  have := s.sp.isLt
  unfold offset
  rw [BitVec.toNat_add,stackNat e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem slotBusy (e : Entry base s) {i : Nat} (fit : i < 96) :
    ¬ free s (offset (stack s) i) := by
  unfold free
  rw [slotNat e fit]
  have := e.room
  omega

theorem keptImage (e : Entry base s) {m : Memory}
    (frame : ∀ p, free s p → ¬writable (pointers 0 s) p → ¬timerWrites (reg s 19) p → m.cells p = s.mem.cells p) :
    HasImage base m := by
  intro i
  have fit : i.val < 43 := i.isLt
  obtain ⟨al,exec,read⟩ := e.code i
  have same (j : Nat) (hj : j < 4) :
      m.cells (offset base (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset base (4*i.val) + BitVec.ofNat 64 j) := by
    rw [addOffset]
    have ok := e.codeFree (4*i.val+j) (by omega)
    exact frame _ ok.1 ok.2.1 ok.2.2
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  unfold Memory.canExec at *
  unfold offset at same
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

end Quic.MaybeKeyUpdate.ARM64
