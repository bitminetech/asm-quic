import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ConnClamp

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n bound : Nat}

def minStreamCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 798,fetchWidth (address b.entry 798) 798,[]⟩]

theorem minStreamCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (minStreamCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 798)
    (by change 798 + _ ≤ 1040;have := (fw 798).2;omega) (fw 798).1 noAccess) ?_
  exact .empty

def minStreamLog (b : Buffers) (n bound : Nat) :=
  if n ≤ bound then minStreamCheckLog b else minStreamCheckLog b ++
    [⟨address b.entry 802,fetchWidth (address b.entry 802) 802,[]⟩]

theorem minStreamScope (e : Loaded l a) (n bound : Nat) :
    Scoped .linuxRV a.b (minStreamLog a.b n bound) := by
  have fw : 0 < fetchWidth (address a.b.entry 802) 802 ∧ fetchWidth (address a.b.entry 802) 802 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  unfold minStreamLog
  split
  · exact minStreamCheckScope e
  · exact (minStreamCheckScope e).append (.cons (e.geometry.observed (d := 802)
      (by change 802 + _ ≤ 1040;omega) fw.1 noAccess) .empty)

theorem minStream (e : Loaded l a) (src : CreditAt l a s q 798 n)
    (cap : HasNat s 29 bound) :
    ∃ t, Path engine .linuxRV a.b (minStreamLog a.b n bound) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 804 (min n bound) := by
  have h := src.active
  obtain ⟨x,lhs,hx⟩ := cap
  obtain ⟨y,rhs,hy⟩ := src.bytesLeft
  obtain ⟨sent,rs,hs⟩ := src.sent
  obtain ⟨endAt,re,he⟩ := src.last
  have branch := one_branch e h.atSite (lhs := 29) (rhs := 12) (target := 804) (by decide +kernel)
    (inst798 s (e.controls _ h.atSite.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ge.holds x y = decide (n ≤ bound) := by
    simp [Condition.holds,hx,hy]
  rw [minStreamLog,minStreamCheckLog,e.located.entry]
  by_cases ok : n ≤ bound
  · simp only [test,decide_eq_true_eq,if_pos ok,Nat.min_eq_left ok] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.jumpNext branch.2,
      ⟨sent,jump_keeps rs (by decide) (by decide),hs⟩,⟨endAt,jump_keeps re (by decide) (by decide),he⟩,
      ⟨y,jump_keeps rhs (by decide) (by decide),hy⟩⟩
  · simp only [test,decide_eq_true_eq,if_neg ok,Nat.min_eq_right (by omega : bound ≤ n)] at branch ⊢
    let v := skipStep l.actualEntry 798 s
    have site : At (a := a) l v 802 := branch.2
    have arg : HasWord v 29 x := skip_keeps lhs (by decide) (by decide)
    obtain ⟨mv,finish⟩ := one_add e site (lhs := 0) (rhs := 29) (dst := 12) (by decide +kernel)
      (inst802 v (e.controls _ site.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg rfl
    rw [show (0 : Address)+x = x by simp] at mv finish
    exact ⟨_,branch.1.path.append mv.path,rfl,(h.skipNext branch.2).regNext finish (by decide),
      ⟨sent,(skip_keeps rs (by decide) (by decide)).regKeep (by decide),hs⟩,
      ⟨endAt,(skip_keeps re (by decide) (by decide)).regKeep (by decide),he⟩,
      ⟨x,word_set (validReg _ (by decide)) _,hx⟩⟩

def minConnCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 830,fetchWidth (address b.entry 830) 830,[]⟩]

theorem minConnCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (minConnCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 830)
    (by change 830 + _ ≤ 1040;have := (fw 830).2;omega) (fw 830).1 noAccess) ?_
  exact .empty

def minConnLog (b : Buffers) (n bound : Nat) :=
  if n ≤ bound then minConnCheckLog b else minConnCheckLog b ++
    [⟨address b.entry 834,fetchWidth (address b.entry 834) 834,[]⟩]

theorem minConnScope (e : Loaded l a) (n bound : Nat) :
    Scoped .linuxRV a.b (minConnLog a.b n bound) := by
  have fw : 0 < fetchWidth (address a.b.entry 834) 834 ∧ fetchWidth (address a.b.entry 834) 834 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  unfold minConnLog
  split
  · exact minConnCheckScope e
  · exact (minConnCheckScope e).append (.cons (e.geometry.observed (d := 834)
      (by change 834 + _ ≤ 1040;omega) fw.1 noAccess) .empty)

theorem minConn (e : Loaded l a) (src : CreditAt l a s q 830 n)
    (cap : HasNat s 29 bound) :
    ∃ t, Path engine .linuxRV a.b (minConnLog a.b n bound) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 836 (min n bound) := by
  have h := src.active
  obtain ⟨x,lhs,hx⟩ := cap
  obtain ⟨y,rhs,hy⟩ := src.bytesLeft
  obtain ⟨sent,rs,hs⟩ := src.sent
  obtain ⟨endAt,re,he⟩ := src.last
  have branch := one_branch e h.atSite (lhs := 29) (rhs := 12) (target := 836) (by decide +kernel)
    (inst830 s (e.controls _ h.atSite.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ge.holds x y = decide (n ≤ bound) := by
    simp [Condition.holds,hx,hy]
  rw [minConnLog,minConnCheckLog,e.located.entry]
  by_cases ok : n ≤ bound
  · simp only [test,decide_eq_true_eq,if_pos ok,Nat.min_eq_left ok] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.jumpNext branch.2,
      ⟨sent,jump_keeps rs (by decide) (by decide),hs⟩,⟨endAt,jump_keeps re (by decide) (by decide),he⟩,
      ⟨y,jump_keeps rhs (by decide) (by decide),hy⟩⟩
  · simp only [test,decide_eq_true_eq,if_neg ok,Nat.min_eq_right (by omega : bound ≤ n)] at branch ⊢
    let v := skipStep l.actualEntry 830 s
    have site : At (a := a) l v 834 := branch.2
    have arg : HasWord v 29 x := skip_keeps lhs (by decide) (by decide)
    obtain ⟨mv,finish⟩ := one_add e site (lhs := 0) (rhs := 29) (dst := 12) (by decide +kernel)
      (inst834 v (e.controls _ site.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg rfl
    rw [show (0 : Address)+x = x by simp] at mv finish
    exact ⟨_,branch.1.path.append mv.path,rfl,(h.skipNext branch.2).regNext finish (by decide),
      ⟨sent,(skip_keeps rs (by decide) (by decide)).regKeep (by decide),hs⟩,
      ⟨endAt,(skip_keeps re (by decide) (by decide)).regKeep (by decide),he⟩,
      ⟨x,word_set (validReg _ (by decide)) _,hx⟩⟩

end Quic.StreamOut.RISCV64
