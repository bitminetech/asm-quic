import Proofs.QuicConnTellReadWord
import Proofs.QuicConnTellRISCV64GateSites
import Proofs.QuicConnTellRISCV64Prologue

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

structure Active (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (i : Nat) : Prop where
  atSite : At (a := a) l t i
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  actions : HasWord t 26 a.b.actions
  reserve : HasWord t 19 a.b.reserve
  connection : HasWord t 9 a.b.connection


def setupLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[(.read,b.request,8)]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped .linuxRV a.b (setupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 536;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 536;have := (fw 30).2;omega) (fw 30).1 (singleAccess
      (x := (.read,a.b.request,8)) (g.argRead))) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 536;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 536;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by change 36 + _ ≤ 536;have := (fw 36).2;omega) (fw 36).1 noAccess) ?_
  exact .empty


theorem setup (e : Loaded l a)
    (input : HeapAlloc.readLE (bytes a a.initial) a.b.request.toNat 8 = a.b.layout.conn) (c : Children RAMMachine) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (setupLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (saved a.initial) ∧
      Active l a t 38 := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,reserve,actions⟩ := prologue e c
  have g := e.geometry
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arena rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 (a.b.arena)
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 25 (a.b.arena) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 11 a.b.request := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd1 : canRead a.b (a.b.request) 8 := by
    refine ⟨by decide,?_,?_⟩
    · exact g.aligned _ (by simp)
    · exact g.argRead
  have fit1 : (a.b.request).toNat+8 ≤ 2^64 :=
    g.args
  have req1 : reg u1 .x11 = a.b.request := by
    change u1.regs.get? .x11 = some a.b.request at src1
    simp [reg,src1]
  have val1 : mappedBytes (mapping a u1) (a.b.request) 8 = BitVec.ofNat 64 a.b.layout.conn :=
    (mappedWord fit1 rfl).trans (bank.conn g input)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 11) (dst := 9) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 0 rfl (a.b.request) (by change a.b.request+0 = _;simp) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 9 (BitVec.ofNat 64 a.b.layout.conn)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[(.read,reg u1 .x11,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,req1] at r1
  have h2 : HasWord u2 9 (BitVec.ofNat 64 a.b.layout.conn) := word_set (validReg _ (by decide)) _
  have ar : HasWord u2 25 a.b.arena := by
    apply HasWord.regKeep _ (by decide)
    exact h1
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 ar rfl
  rw [show BitVec.ofNat 64 a.b.layout.conn + a.b.arena = a.b.connection by rw [BitVec.add_comm];rfl] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 9 (a.b.connection)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have ar3 : HasWord u3 12 a.b.reserve := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact reserve
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 12) (dst := 19) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ar3 rfl
  rw [show (0 : Address) + (a.b.reserve) = a.b.reserve by simp] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 19 (a.b.reserve)
  change At (a := a) l u4 36 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 19 (a.b.reserve) := word_set (validReg _ (by decide)) _
  have ar4 : HasWord u4 13 a.b.actions := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact actions
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 13) (dst := 26) (by decide +kernel)
    (inst36 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ar4 rfl
  rw [show (0 : Address) + (a.b.actions) = a.b.actions by simp] at mv4 p5
  let u5 := regStep l.actualEntry 36 u4 26 (a.b.actions)
  change At (a := a) l u5 38 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 36,
    fetchWidth (address l.actualEntry 36) 36,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 26 (a.b.actions) := word_set (validReg _ (by decide)) _
  refine ⟨u0,u5,beg,r0.append (r1.append (r2.append (r3.append r4))),bank,p5,?_,?_,h5,?_,?_⟩
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h1
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h4
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h3

end Quic.ConnTell.RISCV64
