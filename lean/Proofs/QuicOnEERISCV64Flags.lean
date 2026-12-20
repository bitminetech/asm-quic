import Proofs.QuicOnEERISCV64Gate

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

variable {q : Pending} {mark : Address}

def checkProtocolLog (b : Buffers) : List Event :=
  [⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
   ⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩]

theorem checkProtocolScope (e : Loaded l a) : Scoped .linuxRV a.b (checkProtocolLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 388;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 322)
    (by change 322 + _ ≤ 388;have := (fw 322).2;omega) (fw 322).1 noAccess) ?_
  exact .empty

theorem checkProtocol (e : Loaded l a) (c : Children RAMMachine) (h : ScanAt l a s 318 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((checkProtocolLog a.b).map Observation.step) s t ∧
      ScanAt l a t (if q.negotiated then 324 else 346) q mark := by
  have f := h.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst318 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.flags 1 rfl
  let u := regStep l.actualEntry 318 s 10 (indicators q &&& 1)
  change At (a := a) l u 322 at p1
  have bit : HasWord u 10 (indicators q &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 346)
    (by decide +kernel) (inst322 u (e.controls _ p1.frame).2.1) .eq 24 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 318) 318 s,observe (address l.actualEntry 322) 322 u] =
      checkProtocolLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (checkProtocolScope e)
  have flag : (indicators q &&& 1) = 0 ↔ q.negotiated = false := by
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := f.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w21 : HasWord u 21 (indicators q) := h.flags.regKeep (by decide)
  cases eq : q.negotiated
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨br.2,w2.jump,f.bank⟩,h.outside,h.deferred,w9.jump,w20.jump,w26.jump,w21.jump,?_⟩
    intro data valid
    obtain ⟨lo,hi⟩ := h.params data valid
    have first : HasWord u 24 mark := lo.regKeep (by decide)
    have last : HasWord u 18 (endOf mark data) := hi.regKeep (by decide)
    exact ⟨first.jump,last.jump⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨br.2,w2.skip,f.bank⟩,h.outside,h.deferred,w9.skip,w20.skip,w26.skip,w21.skip,?_⟩
    intro data valid
    obtain ⟨lo,hi⟩ := h.params data valid
    have first : HasWord u 24 mark := lo.regKeep (by decide)
    have last : HasWord u 18 (endOf mark data) := hi.regKeep (by decide)
    exact ⟨first.skip,last.skip⟩

def checkParametersLog (b : Buffers) : List Event :=
  [⟨address b.entry 324,fetchWidth (address b.entry 324) 324,[]⟩,
   ⟨address b.entry 328,fetchWidth (address b.entry 328) 328,[]⟩]

theorem checkParametersScope (e : Loaded l a) : Scoped .linuxRV a.b (checkParametersLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 324)
    (by change 324 + _ ≤ 388;have := (fw 324).2;omega) (fw 324).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by change 328 + _ ≤ 388;have := (fw 328).2;omega) (fw 328).1 noAccess) ?_
  exact .empty

theorem checkParameters (e : Loaded l a) (c : Children RAMMachine) (h : ScanAt l a s 324 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((checkParametersLog a.b).map Observation.step) s t ∧
      ScanAt l a t (if q.params.isSome then 330 else 352) q mark := by
  have f := h.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst324 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.flags 2 rfl
  let u := regStep l.actualEntry 324 s 10 (indicators q &&& 2)
  change At (a := a) l u 328 at p1
  have bit : HasWord u 10 (indicators q &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 352)
    (by decide +kernel) (inst328 u (e.controls _ p1.frame).2.1) .eq 24 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 324) 324 s,observe (address l.actualEntry 328) 328 u] =
      checkParametersLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (checkParametersScope e)
  have flag : (indicators q &&& 2) = 0 ↔ q.params.isSome = false := by
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := f.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w21 : HasWord u 21 (indicators q) := h.flags.regKeep (by decide)
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨br.2,w2.jump,f.bank⟩,h.outside,h.deferred,w9.jump,w20.jump,w26.jump,w21.jump,?_⟩
    intro data valid
    obtain ⟨lo,hi⟩ := h.params data valid
    have first : HasWord u 24 mark := lo.regKeep (by decide)
    have last : HasWord u 18 (endOf mark data) := hi.regKeep (by decide)
    exact ⟨first.jump,last.jump⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨br.2,w2.skip,f.bank⟩,h.outside,h.deferred,w9.skip,w20.skip,w26.skip,w21.skip,?_⟩
    intro data valid
    obtain ⟨lo,hi⟩ := h.params data valid
    have first : HasWord u 24 mark := lo.regKeep (by decide)
    have last : HasWord u 18 (endOf mark data) := hi.regKeep (by decide)
    exact ⟨first.skip,last.skip⟩

end Quic.OnEE.RISCV64
