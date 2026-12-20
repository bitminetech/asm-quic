import Proofs.QuicOnClientHelloRISCV64Error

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

def firstEvent (b : Buffers) : Event := ⟨b.entry,fetchWidth b.entry 0,[]⟩

def clearLog (b : Buffers) : List Event :=
  [⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩]

def opening (b : Buffers) := (firstEvent b :: initLog b) ++ clearLog b

theorem cleared (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((opening a.b).map Observation.step) a.initial t ∧
    At (a := a) l t 36 ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
      (saved a.initial) ∧
    HasWord t 2 (a.b.fp .linuxRV) ∧ HasWord t 9 a.b.connection ∧
    HasWord t 10 a.b.start ∧ HasWord t 11 a.b.stop ∧ HasWord t 26 a.b.work ∧
    HasWord t 18 a.b.tls ∧ HasWord t 25 a.b.stateBase ∧ HasWord t 20 a.b.stop ∧ HasWord t 21 0 ∧
    HasWord t 22 0 ∧ HasWord t 24 0 := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have sc : Scoped .linuxRV a.b (clearLog a.b) := by
    refine Scoped.cons (g.observed (d := 32) (by change 32 + _ ≤ 1482;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 34) (by change 34 + _ ≤ 1482;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
    exact .empty
  obtain ⟨u,init,p0,m,sp,conn,start,stop,work,tls,base,limit,flags⟩ := prologue e c
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 22) (by decide +kernel)
    (inst32 u (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let v := regStep l.actualEntry 32 u 22 0
  change At (a := a) l v 34 at p1
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 24) (by decide +kernel)
    (inst34 v (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 34 v 24 0
  change At (a := a) l w 36 at p2
  have events : [observe (address l.actualEntry 32) 32 u,observe (address l.actualEntry 34) 34 v] =
      clearLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] u w at path
  rw [events] at path
  have key : HasWord v 22 0 := word_set (validReg _ (by decide)) _
  exact ⟨w,init.append (.block path sc),p2,m,
    (sp.regKeep (by decide)).regKeep (by decide),
    (conn.regKeep (by decide)).regKeep (by decide),
    (start.regKeep (by decide)).regKeep (by decide),
    (stop.regKeep (by decide)).regKeep (by decide),
    (work.regKeep (by decide)).regKeep (by decide),
    (tls.regKeep (by decide)).regKeep (by decide),
    (base.regKeep (by decide)).regKeep (by decide),
    (limit.regKeep (by decide)).regKeep (by decide),
    (flags.regKeep (by decide)).regKeep (by decide),
    key.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.OnClientHello.RISCV64
