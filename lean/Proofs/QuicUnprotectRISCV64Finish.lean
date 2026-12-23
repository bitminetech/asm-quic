import Proofs.QuicUnprotectRISCV64Loop

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition)

def loopLog (base : Address) (s : RAMMachine) (i : Nat) : Nat → List Event
  | 0 => [quiet base 124]
  | k+1 => byteLog base s i ++ loopLog base s (i+1) k

theorem loopLength (base : Address) (s : RAMMachine) (i k : Nat) :
    (loopLog base s i k).length = 7*k+1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [loopLog,List.length_append,ih];simp [byteLog];omega

theorem loopPath (e : Entry p base s perm) (fit : (pointers s).fits) (start : Armed p s z)
    (h : Moving p base s z t i k) (sum : i+k = 16) :
    ∃ u, Path base t (loopLog base s i k) u ∧ At p base s u 142 ∧ Sampled p s u := by
  induction k generalizing t i with
  | zero =>
    have eq : i = 16 := by omega
    subst i
    have count : HasWord t 12 0 := h.count
    obtain ⟨path,done⟩ := h.pos.branch (dest:=142) e count (.inr (valid 12 (by decide)))
      (zero _) (.inl rfl) .eq 18 site124 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
    simp only [Condition.holds,decide_true,if_true] at path done
    have outside : ∀ a, ¬within (pointers s).hp.sample 16 a →
        (view p t).byteAt a = (view p z).byteAt a := by
      intro a off
      rw [h.data,if_neg (show ¬Quic.Copy.Inside _ _ _ from off)]
    exact ⟨_,path,done,h.sp.jump,h.key.jump,h.packet.jump,h.off.jump,h.scratch.jump,
      Sampled.slotsKept e start.slots outside,initializedJump h.init,
      e.buffers.transfer fit (fun a off => start.same a fun narrowHit => off (narrow e narrowHit)) h.data⟩
  | succ k ih =>
    obtain ⟨u,path,h'⟩ := oneByte e fit h sum
    obtain ⟨v,rest,endState⟩ := ih h' (by omega)
    exact ⟨v,path.trans rest,endState⟩

theorem unalignedPath (e : Entry p base s perm) (fit : (pointers s).fits) (h : Armed p s t)
    (pos : At p base s t 96) (al : (pointers s).source.toNat%8 ≠ 0) :
    ∃ u, Path base t (slowLog base s ++ loopLog base s 0 16) u ∧
      At p base s u 142 ∧ Sampled p s u := by
  obtain ⟨v,path,c,w,len⟩ := slow e h pos al
  have m : Moving p base s v v 0 16 := by
    refine ⟨c,w.sp,w.key,w.packet,w.off,w.scratch,w.init,?_,?_,len,Quic.Copy.copied_zero _ _ _⟩
    · simpa only [atByte,BitVec.add_zero] using w.dst
    · simpa only [atByte,BitVec.add_zero] using w.src
  obtain ⟨u,more,last⟩ := loopPath e fit w m (by decide)
  exact ⟨u,path.trans more,last⟩

#print axioms unalignedPath
end Quic.Unprotect.RISCV64
