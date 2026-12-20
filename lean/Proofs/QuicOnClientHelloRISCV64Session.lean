import Proofs.QuicOnClientHelloRandomSpan
import Proofs.QuicOnClientHelloRISCV64Random

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

structure SessionAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  tail : Span a.b (bytes a s) (a.b.start+2+32) xs
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 0
  cursor : HasWord s 10 (a.b.start+2+32)
  stop : HasWord s 11 a.b.stop

def sessionLog (b : Buffers) : List Event :=
  [⟨address b.entry 110,fetchWidth (address b.entry 110) 110,[]⟩,
   ⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩]

theorem sessionScope (e : Loaded l a) : Scoped .linuxRV a.b (sessionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 110)
    (by change 110 + _ ≤ 1482;have := (fw 110).2;omega) (fw 110).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 1482;have := (fw 114).2;omega) (fw 114).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 1482;have := (fw 116).2;omega) (fw 116).1 noAccess) ?_
  exact .empty

theorem checkSession (e : Loaded l a) (c : Children RAMMachine) {xs : Wire}
    (h : LegacyAt l a s xs 110) (full : 32 ≤ xs.length) :
    ∃ t, Route engine .linuxRV a.b c ((sessionLog a.b).map Observation.step) s t ∧
      SessionAt l a t (xs.drop 32) (if xs.drop 32 = [] then 1412 else 120) := by
  have tail := h.tail.dropRandom full
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (by decide +kernel)
    (inst110 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.next 32 rfl
  let u := regStep l.actualEntry 110 s 10 (a.b.start+2+32)
  change At (a := a) l u 114 at p1
  have cur : HasWord u 10 (a.b.start+2+32) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst114 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    (h.limit.regKeep (by decide)) rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let v := regStep l.actualEntry 114 u 11 a.b.stop
  change At (a := a) l v 116 at p2
  have stop : HasWord v 11 a.b.stop := word_set (validReg _ (by decide)) _
  have w10 : HasWord v 10 (a.b.start+2+32) := cur.regKeep (by decide)
  have cmp := one_branch e p2 (lhs := 10) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst116 v (e.controls _ p2.frame).2.2) .ge 1296 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w10 stop rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 110) 110 s,observe (address l.actualEntry 114) 114 u,
      observe (address l.actualEntry 116) 116 v] = sessionLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append cmp.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (sessionScope e)
  have w2 : HasWord v 2 (a.b.fp .linuxRV) := (h.exit.sp.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord v 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord v 20 a.b.stop := (h.limit.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord v 26 a.b.work := (h.work.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord v 18 a.b.tls := (h.tls.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord v 25 a.b.stateBase := (h.base.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord v 22 0 := (h.key.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord v 24 0 := (h.group.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord v 21 0 := (h.flags.regKeep (by decide)).regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,tail.atEnd] at cmp run
  by_cases done : xs.drop 32 = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump,stop.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip,stop.skip⟩

end Quic.OnClientHello.RISCV64
