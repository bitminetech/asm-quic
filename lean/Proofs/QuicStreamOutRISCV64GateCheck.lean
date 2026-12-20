import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64GateCheckSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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


variable {n : Nat} {gate : MayElicit.Input}

def permits (gate : MayElicit.Input) := MayElicit.allowed {gate with needsReference := 1}

def checkResetLog (b : Buffers) : List Event :=
  [⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[]⟩]

theorem checkResetScope (e : Loaded l a) : Scoped .linuxRV a.b (checkResetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 1040;have := (fw 130).2;omega) (fw 130).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by change 132 + _ ≤ 1040;have := (fw 132).2;omega) (fw 132).1 noAccess) ?_
  exact .empty

theorem checkReset (e : Loaded l a) (h : Active l a s 130 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate) :
    ∃ t, Path engine .linuxRV a.b (checkResetLog a.b) s t ∧
      t.mem = s.mem ∧ Active l a t (if permits gate then 134 else 290) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst130 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 130 s 10 (decision gate)
  change At (a := a) l u 132 at pc
  have f : Active l a u 132 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 290) (by decide +kernel)
    (inst132 u (e.controls _ pc.frame).2.1) .eq 158 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate) 0 = !permits gate := by
    rw [decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl];cases permits gate <;> decide
  simp only [test] at branch
  rw [checkResetLog,e.located.entry]
  cases allow : permits gate
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.skipNext branch.2⟩

def checkStopLog (b : Buffers) : List Event :=
  [⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[]⟩]

theorem checkStopScope (e : Loaded l a) : Scoped .linuxRV a.b (checkStopLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 332)
    (by change 332 + _ ≤ 1040;have := (fw 332).2;omega) (fw 332).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 1040;have := (fw 334).2;omega) (fw 334).1 noAccess) ?_
  exact .empty

theorem checkStop (e : Loaded l a) (h : Active l a s 332 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate) :
    ∃ t, Path engine .linuxRV a.b (checkStopLog a.b) s t ∧
      t.mem = s.mem ∧ Active l a t (if permits gate then 336 else 456) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst332 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 332 s 10 (decision gate)
  change At (a := a) l u 334 at pc
  have f : Active l a u 334 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 456) (by decide +kernel)
    (inst334 u (e.controls _ pc.frame).2.1) .eq 122 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 332,fetchWidth (address l.actualEntry 332) 332,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate) 0 = !permits gate := by
    rw [decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl];cases permits gate <;> decide
  simp only [test] at branch
  rw [checkStopLog,e.located.entry]
  cases allow : permits gate
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.skipNext branch.2⟩

def checkCreditLog (b : Buffers) : List Event :=
  [⟨address b.entry 510,fetchWidth (address b.entry 510) 510,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 512,fetchWidth (address b.entry 512) 512,[]⟩]

theorem checkCreditScope (e : Loaded l a) : Scoped .linuxRV a.b (checkCreditLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 510)
    (by change 510 + _ ≤ 1040;have := (fw 510).2;omega) (fw 510).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by change 512 + _ ≤ 1040;have := (fw 512).2;omega) (fw 512).1 noAccess) ?_
  exact .empty

theorem checkCredit (e : Loaded l a) (h : Active l a s 510 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate) :
    ∃ t, Path engine .linuxRV a.b (checkCreditLog a.b) s t ∧
      t.mem = s.mem ∧ Active l a t (if permits gate then 514 else 638) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst510 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 510 s 10 (decision gate)
  change At (a := a) l u 512 at pc
  have f : Active l a u 512 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 638) (by decide +kernel)
    (inst512 u (e.controls _ pc.frame).2.1) .eq 126 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 510,fetchWidth (address l.actualEntry 510) 510,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate) 0 = !permits gate := by
    rw [decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl];cases permits gate <;> decide
  simp only [test] at branch
  rw [checkCreditLog,e.located.entry]
  cases allow : permits gate
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,f.skipNext branch.2⟩

def resultLog (b : Buffers) : Control → List Event
  | .reset => checkResetLog b
  | .stop => checkStopLog b
  | .credit => checkCreditLog b

def emitAt : Control → Nat
  | .reset => 134
  | .stop => 336
  | .credit => 514

theorem checkGate (e : Loaded l a) (ctx : GateContext) (h : AfterGate l a s ctx) :
    ∃ t, Path engine .linuxRV a.b (resultLog a.b ctx.c) s t ∧
      t.mem = s.mem ∧ Active l a t
        (if permits ctx.gate then emitAt ctx.c else guardExit ctx.c .skip) ctx.n := by
  obtain ⟨c,gate,m,n⟩ := ctx
  cases c
  · exact checkReset e h.active h.result
  · exact checkStop e h.active h.result
  · exact checkCredit e h.active h.result

theorem resultScope (e : Loaded l a) (c : Control) :
    Scoped .linuxRV a.b (resultLog a.b c) := by
  cases c
  · exact checkResetScope e
  · exact checkStopScope e
  · exact checkCreditScope e

end Quic.StreamOut.RISCV64
