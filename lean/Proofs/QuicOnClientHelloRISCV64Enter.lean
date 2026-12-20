import Proofs.QuicOnClientHelloRISCV64Clear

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

def guardLog (b : Buffers) : List Event :=
  [⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[]⟩,
   ⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped .linuxRV a.b (guardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 36)
    (by change 36 + _ ≤ 1482;have := (fw 36).2;omega) (fw 36).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by change 40 + _ ≤ 1482;have := (fw 40).2;omega) (fw 40).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 1482;have := (fw 44).2;omega) (fw 44).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 46)
    (by change 46 + _ ≤ 1482;have := (fw 46).2;omega) (fw 46).1 noAccess) ?_
  exact .empty

structure Header (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  exit : ExitAt l a s off
  slots : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) (saved a.initial)
  conn : HasWord s 9 a.b.connection
  start : HasWord s 10 a.b.start
  stop : HasWord s 11 a.b.stop
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 0
  two : HasWord s 13 2

def enterLog (b : Buffers) :=
  opening b ++ guardLog b

theorem enter (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((enterLog a.b).map Observation.step) a.initial t ∧
      Header l a t (if a.b.input.size < 2 then 1412 else 50) := by
  have len : (a.b.stop-a.b.start).toNat = a.b.input.size :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr e.geometry.ordered)
  obtain ⟨s,init,p0,m,sp,conn,start,stop,work,tls,base,limit,flags,key,group⟩ := cleared e c
  have branch := one_bltu e p0 (lhs := 11) (rhs := 10) (target := 1412)
    (by decide +kernel) (inst36 s (e.controls _ p0.frame).2.2) 1376 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) stop start rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg (Nat.not_lt.mpr e.geometry.ordered)] at branch
  let u := skipStep l.actualEntry 36 s
  have p1 : At (a := a) l u 40 := branch.2
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 11) (rhs := 10) (dst := 12)
    (by decide +kernel) (inst40 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop.skip start.skip rfl
  let v := regStep l.actualEntry 40 u 12 (a.b.stop-a.b.start)
  change At (a := a) l v 44 at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 13) (by decide +kernel)
    (inst44 v (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 44 v 13 2
  change At (a := a) l w 46 at p3
  have count : HasWord v 12 (a.b.stop-a.b.start) := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p3 (lhs := 12) (rhs := 13) (target := 1412)
    (by decide +kernel) (inst46 w (e.controls _ p3.frame).2.2) 1366 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (count.regKeep (by decide))
    (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 36) 36 s,observe (address l.actualEntry 40) 40 u,
      observe (address l.actualEntry 44) 44 v,observe (address l.actualEntry 46) 46 w] =
      guardLog a.b := by rw [← e.located.entry];rfl
  have path := branch.1.path.append (r1.path.append (r2.path.append cmp.1.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have run := init.append (.block path (guardScope e))
  rw [len,show (2 : Address).toNat = 2 by rfl] at cmp run
  have w2 : HasWord w 2 (a.b.fp .linuxRV) :=
    (sp.skip.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord w 9 a.b.connection :=
    (conn.skip.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord w 10 a.b.start :=
    (start.skip.regKeep (by decide)).regKeep (by decide)
  have w11 : HasWord w 11 a.b.stop :=
    (stop.skip.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord w 26 a.b.work :=
    (work.skip.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord w 20 a.b.stop :=
    (limit.skip.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord w 18 a.b.tls :=
    (tls.skip.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord w 25 a.b.stateBase :=
    (base.skip.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord w 22 0 :=
    (key.skip.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord w 24 0 :=
    (group.skip.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord w 21 0 :=
    (flags.skip.regKeep (by decide)).regKeep (by decide)
  have w13 : HasWord w 13 2 := word_set (validReg _ (by decide)) _
  by_cases short : a.b.input.size < 2
  · simp only [decide_eq_true_eq,if_pos short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.jump,⟨m.value⟩⟩,m,w9.jump,w10.jump,w11.jump,
      w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w13.jump⟩⟩
  · simp only [decide_eq_true_eq,if_neg short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.skip,⟨m.value⟩⟩,m,w9.skip,w10.skip,w11.skip,
      w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w13.skip⟩⟩

end Quic.OnClientHello.RISCV64
