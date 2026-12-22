import Proofs.QuicExpandLabelRISCV64Byte


noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def byteLog (base : Address) (root : Nat) (l : Address) (src : Address) (off k : Nat) : Nat → List Event
  | 0 => [quiet base (root+28)]
  | n+1 => [quiet base (root+28)] ++ (byteMoveLog base root l src off k ++ byteLog base root l src off (k+1) n)

theorem byteLength (base : Address) (root : Nat) (l : Address) (src : Address) (off k n : Nat) :
    (byteLog base root l src off k n).length = 7*n+1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [byteLog,List.length_append,ih,byteMoveLog,List.length_cons,List.length_nil];omega

theorem byteLoop (e : Entry p base s perm) (o : Origin root)
    (h : Moving tag p base src s z t root (root+28) off m len k)
    (extent : ReadSpan p s src off len) (room : len ≤ 128) (fit : k+n = len) :
    ∃ u, Path base t (byteLog base root (stack s) src off k n) u ∧
      Moving tag p base src s z u root (root+46) off m len len := by
  have op : Certified (root+28) 2 (.BTYPE (18,r 0,r 12,.BEQ)) := by
    rcases o with rfl|rfl|rfl|rfl|rfl
    · exact child28
    · exact site128
    · exact site286
    · exact site374
    · exact site502
  have obs : ∀ u, observe (offset base (root+28)) (root+28) u = quiet base (root+28) := by
    intro u
    rcases o with rfl|rfl|rfl|rfl|rfl <;> rfl
  induction n generalizing k t with
  | zero =>
    have eq : k = len := by omega
    subst k
    obtain ⟨q,a⟩ := h.live.pos.branch (dest:=root+46) e h.num (.inr (valid 12 (by decide)))
      (zero _) (.inl rfl) .eq 18 op (by rcases o with rfl|rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
      (by rcases o with rfl|rfl|rfl|rfl|rfl <;> decide)
    simp only [obs,Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Nat.sub_self,
      show BitVec.ofNat 64 0 = 0 from rfl,if_true] at q a
    exact ⟨_,q,h.jump a⟩
  | succ n ih =>
    obtain ⟨q,a⟩ := h.live.pos.branch (dest:=root+46) e h.num (.inr (valid 12 (by decide)))
      (zero _) (.inl rfl) .eq 18 op (by rcases o with rfl|rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
      (by rcases o with rfl|rfl|rfl|rfl|rfl <;> decide)
    have nz : BitVec.ofNat 64 (len-k) ≠ 0 := by
      intro eq
      have bad := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at bad
      change len-k = 0 at bad
      omega
    simp only [obs,Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at q a
    obtain ⟨v,r,g⟩ := byteMove e o (h.skip a) extent room (by omega)
    obtain ⟨u,tail,last⟩ := ih g (by omega)
    exact ⟨u,q.trans (r.trans tail),last⟩

end Quic.ExpandLabel.RISCV64
