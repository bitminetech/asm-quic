import Proofs.QuicCrxCompactRISCV64CopyByte

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Contents after exactly n forward stores, including the unchanged suffix and gaps. -/
def copied (m : Bytes) (block : Word) (taken n : Nat) : Bytes := fun p =>
  let i := (p - block).toNat
  if i < n then m (offset block (i + taken)) else m p

theorem copiedZero (m : Bytes) (block : Word) (taken : Nat) : copied m block taken 0 = m := by
  funext p
  simp [copied]

theorem indexAt (block : Word) (i : Nat) (small : i < 2^64) :
    (offset block i - block).toNat = i := by
  unfold offset
  rw [show block + BitVec.ofNat 64 i - block = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem copiedNext (m : Bytes) (block : Word) (taken i : Nat) (bound : i+taken < 4080) :
    putByte (copied m block taken i) (offset block i)
      (copied m block taken i (offset block (i+taken))) = copied m block taken (i+1) := by
  have read : copied m block taken i (offset block (i+taken)) = m (offset block (i+taken)) := by
    simp only [copied,indexAt block _ (show i+taken < 2^64 by omega),Nat.not_lt.mpr (Nat.le_add_right i taken),
      if_false]
  rw [read]
  funext a
  unfold putByte
  split
  next eq =>
    subst a
    simp only [copied,indexAt block _ (show i < 2^64 by omega),Nat.lt_succ_self,if_true]
  next ne =>
    have notHere : (a-block).toNat ≠ i := by
      intro eq
      apply ne
      rw [←eq,offset,BitVec.ofNat_toNat]
      bv_omega
    simp only [copied,show (a-block).toNat < i+1 ↔ (a-block).toNat < i by omega]

def copyTrace (b block : Word) (taken i : Nat) : Nat → List Observation
  | 0 => [plain b 148]
  | n+1 => byteTrace b (offset block (i+taken)) (offset block i) ++ copyTrace b block taken (i+1) n

theorem copyLength (b block : Word) (taken i n : Nat) :
    (copyTrace b block taken i n).length = 7*n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace,List.length_append,ih]
    change 7 + (7*n+1) = _
    omega

theorem blockAt (entry : Entered machine l s) (n : Nat) (bound : n < 4080) :
    (blockLoan (key l s)).Contains (offset (key l s).block n) :=
  fitContains (offsetFits _ entry.2.1.blockValid n 1 (by change n+1 ≤ 4080;omega) (by decide) .read)

theorem copyLoop (entry : Entered machine l s) (m : Bytes) (taken i n : Nat)
    (room : i+n+taken ≤ 4080) (c : Cursor l s 148)
    (h : Copying c (offset (key l s).block (i+taken)) (offset (key l s).block i) n)
    (mem : liveByte s c.cpu = copied m (key l s).block taken i) :
    ∃ t : Cursor l s 176,
      Executes l s (copyTrace l.actualEntry (key l s).block taken i n) c.cpu t.cpu ∧
      Stable t ∧ liveByte s t.cpu = copied m (key l s).block taken (i+n) := by
  induction n generalizing i c with
  | zero =>
    have a := c.branchAt entry (by decide +kernel) 176 (by decide) (some .a5) none 28 .BEQ
      (.inr (.inr (.inl rfl))) (by change l.actualEntry + 148#64 + 28#64 = l.actualEntry + 176#64;bv_omega)
      rfl 176 (by simp [srcValue,branchCond,h.left])
    exact ⟨c.jump 176,a,(h.jump 176).toStable,mem⟩
  | succ n ih =>
    obtain ⟨d,one,hd,changed⟩ := copyByte entry c h (by omega)
      (blockAt entry _ (by omega)) (blockAt entry _ (by omega))
    rw [offsetAdd,offsetAdd,show i+taken+1 = i+1+taken by omega] at hd
    rw [mem, copiedNext _ _ _ _ (by omega)] at changed
    obtain ⟨t,rest,post,done⟩ := ih (i+1) (by omega) d hd changed
    rw [show i+1+n = i+(n+1) by omega] at done
    exact ⟨t,chainAppend one rest,post,done⟩

end Quic.CrxCompact.RISCV64
