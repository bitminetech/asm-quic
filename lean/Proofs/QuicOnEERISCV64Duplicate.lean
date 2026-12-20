import Proofs.QuicOnEERISCV64MarkSites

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

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def duplicateLog (b : Buffers) : List Event :=
  [⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩,
   ⟨address b.entry 308,fetchWidth (address b.entry 308) 308,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped .linuxRV a.b (duplicateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 388;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by change 308 + _ ≤ 388;have := (fw 308).2;omega) (fw 308).1 noAccess) ?_
  exact .empty

structure MarkAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  loop : LoopAt l a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes a s) cur (payload ++ xs)
  start : HasWord s 10 cur
  last : HasWord s 23 (endOf cur payload)

theorem duplicate (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 304 cur payload xs q mark 57) :
    ∃ t, Route engine .linuxRV a.b c ((duplicateLog a.b).map Observation.step) s t ∧
      MarkAt l a t (if q.params.isSome then 340 else 310) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 11)
    (by decide +kernel) (inst304 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 2 rfl
  let u := regStep l.actualEntry 304 s 11 (indicators q &&& 2)
  change At (a := a) l u 308 at p1
  have g1 : ScanAt l a u 308 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 11 (indicators q &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 11) (rhs := 0) (target := 340)
    (by decide +kernel) (inst308 u (e.controls _ p1.frame).2.1) .ne 32 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 304) 304 s,observe (address l.actualEntry 308) 308 u] =
      duplicateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (duplicateScope e)
  have flag : (indicators q &&& 2) ≠ 0 ↔ q.params.isSome = true := by
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  have start : HasWord u 10 cur := h.start.regKeep (by decide)
  have last : HasWord u 23 (endOf cur payload) := h.last.regKeep (by decide)
  have cursor : HasWord u 19 (endOf cur payload) := h.loop.cursor.regKeep (by decide)
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.skip,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.skip,g1.limit.skip,g1.work.skip,g1.flags.skip,?_⟩,h.loop.input,cursor.skip⟩,
      h.input,start.skip,last.skip⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.skip,hi.skip⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.jump,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.jump,g1.limit.jump,g1.work.jump,g1.flags.jump,?_⟩,h.loop.input,cursor.jump⟩,
      h.input,start.jump,last.jump⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.jump,hi.jump⟩

end Quic.OnEE.RISCV64
