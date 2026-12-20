import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64TestStatus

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

def testAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 930,fetchWidth (address b.entry 930) 930,[(.read,localPtr .linuxRV b 72,8)]⟩,
   ⟨address b.entry 932,fetchWidth (address b.entry 932) 932,[]⟩]

theorem testAdvanceScope (e : Loaded l a) : Scoped .linuxRV a.b (testAdvanceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 930)
    (by change 930 + _ ≤ 1040;have := (fw 930).2;omega) (fw 930).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 72,8)) (g.reportRead (d := 72) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 932)
    (by change 932 + _ ≤ 1040;have := (fw 932).2;omega) (fw 932).1 noAccess) ?_
  exact .empty


theorem testAdvance (e : Loaded l a) (h : Active l a s 930 q.wire.length)
    (eq : frameResult a.b (bytes a a.initial) q job = ans) (ok : ans.status = 0)
    (count : wordAt (bytes a s) (localPtr .linuxRV a.b 64) = BitVec.ofNat 64 ans.report.1)
    (amount : wordAt (bytes a s) (localPtr .linuxRV a.b 72) = BitVec.ofNat 64 ans.report.2)
    (selWord : HasWord s 22 sel.word) :
    ∃ t, Path engine .linuxRV a.b (testAdvanceLog a.b) s t ∧
      Active l a t (if reply ans = .deferred then 998 else 934) q.wire.length ∧
      bytes a t = bytes a s ∧ HasWord t 22 sel.word ∧
      HasWord t 11 (BitVec.ofNat 64 ans.report.2) := by
  have g := e.geometry
  have check := replyAdvance eq ok
  have rd : canRead a.b (localPtr .linuxRV a.b 72) 8 :=
    ⟨by decide,g.localAlign (by decide) (by decide),g.reportRead (by decide)⟩
  have amt : mappedBytes (mapping a s) (localPtr .linuxRV a.b 72) 8 =
      BitVec.ofNat 64 ans.report.2 :=
    (mappedWord (g.reportValid (d := 72) (by decide)) rfl).trans amount
  obtain ⟨mv,p1⟩ := one_load8 e h.atSite (src := 2) (dst := 11) (by decide +kernel)
    (inst930 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 184 rfl (localPtr .linuxRV a.b 72) rfl rd
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [amt] at mv p1
  let u := regStep l.actualEntry 930 s 11 (BitVec.ofNat 64 ans.report.2)
  change At (a := a) l u 932 at p1
  have head := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 930,fetchWidth (address l.actualEntry 930) 930,
    [(.read,reg s .x2+184,8)]⟩] s u at head
  rw [reg2 h.sp] at head
  have h1 : Active l a u 932 q.wire.length := h.regNext p1 (by decide)
  have val : HasWord u 11 (BitVec.ofNat 64 ans.report.2) := word_set (validReg _ (by decide)) _
  have code : HasWord u 22 sel.word := selWord.regKeep (by decide)
  have branch := one_branch e p1 (lhs := 11) (rhs := 0) (target := 998) (by decide +kernel)
    (inst932 u (e.controls _ p1.frame).2.1) .eq 66 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds (BitVec.ofNat 64 ans.report.2) 0 =
      decide (reply ans = .deferred) := decide_eq_decide.mpr check
  rw [testAdvanceLog,e.located.entry]
  by_cases no : reply ans = .deferred
  · simp only [test,decide_eq_true_eq,if_pos no] at branch ⊢
    exact ⟨_,head.append branch.1.path,h1.jumpNext branch.2,rfl,
      jump_keeps code (by decide) (by decide),jump_keeps val (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg no] at branch ⊢
    exact ⟨_,head.append branch.1.path,h1.skipNext branch.2,rfl,
      skip_keeps code (by decide) (by decide),skip_keeps val (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
