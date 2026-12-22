import Proofs.QuicPeerIDOkRISCV64Reduce


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def scanLog (base : Address) (s : RAMMachine) (k : Nat) : Nat → List Event
  | 0 => [quiet base (equalOff+4)]
  | n+1 => [quiet base (equalOff+4)] ++ (pairLog base s k ++ (advanceLog base ++ scanLog base s (k+1) n))

theorem scanLength (base : Address) (s : RAMMachine) (k n : Nat) :
    (scanLog base s k n).length = 9*n+1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [scanLog,List.length_append,ih,pairLog,advanceLog,List.length_cons,List.length_nil];omega

theorem scanLoop (e : Entry p base s perm)
    (h : Scanning p base s z t (equalOff+4) k len) (room : len ≤ 48) (fit : k+n = len) :
    ∃ u, Path base t (scanLog base s k n) u ∧ Scanning p base s z u (equalOff+28) len len := by
  induction n generalizing k t with
  | zero =>
    have eq : k = len := by omega
    subst k
    obtain ⟨q,a⟩ := h.read.fixed.pos.branch (dest:=equalOff+28) e h.remain (.inr (valid 12 (by decide)))
      (zero _) (.inl rfl) .eq 24 equal4 (by rw [offset,BitVec.add_assoc] <;> rfl)
      (by decide)
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Nat.sub_self,
      show BitVec.ofNat 64 0 = 0 from rfl,if_true] at q a
    exact ⟨_,q,h.jump a⟩
  | succ n ih =>
    obtain ⟨q,a⟩ := h.read.fixed.pos.branch (dest:=equalOff+28) e h.remain (.inr (valid 12 (by decide)))
      (zero _) (.inl rfl) .eq 24 equal4 (by rw [offset,BitVec.add_assoc] <;> rfl)
      (by decide)
    have nz : BitVec.ofNat 64 (len-k) ≠ 0 := by
      intro eq
      have bad := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at bad
      change len-k = 0 at bad
      omega
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at q a
    obtain ⟨v,r,g⟩ := reducePair e (h.skip a) (by omega)
    obtain ⟨w,l,f⟩ := advance e g (by omega)
    obtain ⟨u,tail,last⟩ := ih f (by omega)
    exact ⟨u,q.trans (r.trans (l.trans tail)),last⟩

def answer (p : Placement) (s z : RAMMachine) (len : Nat) :=
  (Quic.Equal.reference (view p z).byteAt (idPtr s) (expected s) len).2

theorem decides (acc : Address) (inv : acc = 0 ↔ same p s z len) :
    (if acc = 0 then (1 : Address) else 0) = answer p s z len := by
  unfold answer Quic.Equal.reference
  have equiv := inv.trans (Quic.Equal.spanEquality (view p z).byteAt (idPtr s) (expected s) len).symm
  by_cases zero : acc = 0
  · rw [if_pos zero,if_pos (equiv.mp zero)]
  · rw [if_neg zero,if_neg (fun eq => zero (equiv.mpr eq))]

structure Written (p : Placement) (base : Address) (s t : RAMMachine) (pc : Nat) (v : Address) : Prop where
  fixed : Fixed p base s t pc
  ret : HasWord t 1 (offset base 270)
  value : rd p t (slot s 44) = v

theorem reg13 (h : HasWord t 13 v) : reg t .x13 = v := by
  change t.regs.get? .x13 = some v at h
  simp [reg,h]

theorem reg14 (h : HasWord t 14 v) : reg t .x14 = v := by
  change t.regs.get? .x14 = some v at h
  simp [reg,h]

theorem emitAnswer (e : Entry p base s perm) (h : Scanning p base s z t (equalOff+28) len len) :
    ∃ u, Path base t [quiet base (equalOff+28),touch base (equalOff+32) true (slot s 44) 8] u ∧
      Written p base s u (equalOff+34) (answer p s z len) := by
  obtain ⟨acc,hv,inv⟩ := h.acc
  obtain ⟨p0,a⟩ := h.read.fixed.pos.isZero e hv
  rw [decides acc inv] at p0 a
  have f := h.read.other a (by decide) (by decide)
  have out := carried a h.out (by decide)
  obtain ⟨p1,b⟩ := a.store8 e out (written a (by decide)) (.inr (valid 13 (by decide))) (.inr (valid 14 (by decide)))
    0 equal32 (d:=slot s 44) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
    (slotGrant s (by decide)) (slotAligned e (by decide))
  have obs : ∀ u, HasWord u 13 (slot s 44) → observe (offset base (equalOff+32)) (equalOff+32) u =
      touch base (equalOff+32) true (slot s 44) 8 := by
    intro u v;rw [← reg13 v];rfl
  rw [obs _ out] at p1
  exact ⟨_,p0.trans p1,f.fixed.save e b (by decide) (by decide),f.ret.stored,
    storedWord e (slotGrant s (by decide)) _⟩

end Quic.PeerIDOk.RISCV64
