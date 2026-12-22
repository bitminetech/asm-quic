import Proofs.QuicExpandLabelRISCV64Word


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

def wordLog (base : Address) (l : Address) (src : Address) (off k : Nat) : Nat → List Event
  | 0 => [quiet base (copyOff+12)]
  | n+1 => [quiet base (copyOff+12)] ++ (wordMoveLog base l src off k ++ wordLog base l src off (k+8) n)

theorem wordLength (base : Address) (l : Address) (src : Address) (off k n : Nat) :
    (wordLog base l src off k n).length = 7*n+1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [wordLog,List.length_append,ih,wordMoveLog,List.length_cons,List.length_nil];omega

theorem wordTest (e : Entry p base s perm) (h : Moving tag p base src s z t copyOff (copyOff+12) off m len k)
    (room : len ≤ 128) (eight : HasWord t 14 8) :
    ∃ u, Path base t [quiet base (copyOff+12)] u ∧
      Moving tag p base src s z u copyOff (if len-k < 8 then copyOff+28 else copyOff+16) off m len k ∧
      HasWord u 14 8 := by
  obtain ⟨q,a⟩ := h.live.pos.bltu (dest:=copyOff+28) e h.num (.inr (valid 12 (by decide)))
    eight (.inr (valid 14 (by decide))) 16 child12 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : len-k < 2^64),
    show (8 : Address).toNat = 8 from rfl] at q a
  by_cases done : len-k < 8
  · simp only [if_pos done] at q a ⊢
    exact ⟨_,q,h.jump a,eight.jump⟩
  · simp only [if_neg done] at q a ⊢
    exact ⟨_,q,h.skip a,eight.skip⟩

theorem wordLoop (e : Entry p base s perm) (fast : mask (stack s) src off = 0)
    (h : Moving tag p base src s z t copyOff (copyOff+12) off m len k)
    (extent : ReadSpan p s src off len) (room : len ≤ 128) (multiple : k % 8 = 0)
    (fit : k+8*n ≤ len) (last : len < k+8*n+8) (eight : HasWord t 14 8) :
    ∃ u, Path base t (wordLog base (stack s) src off k n) u ∧
      Moving tag p base src s z u copyOff (copyOff+28) off m len (k+8*n) := by
  induction n generalizing k t with
  | zero =>
    obtain ⟨u,q,g,_⟩ := wordTest e h room eight
    rw [if_pos (by omega : len-k < 8)] at g
    exact ⟨u,q,g⟩
  | succ n ih =>
    obtain ⟨v,q,g,r⟩ := wordTest e h room eight
    rw [if_neg (by omega : ¬ len-k < 8)] at g
    obtain ⟨w,a,b,c⟩ := wordMove e fast multiple g extent room (by omega) r
    obtain ⟨u,tail,finish⟩ := ih b (by omega) (by omega) (by omega) c
    rw [show k+8+8*n = k+8*(n+1) by omega] at finish
    exact ⟨u,q.trans (a.trans tail),finish⟩

end Quic.ExpandLabel.RISCV64
