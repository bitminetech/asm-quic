import Proofs.QuicOnAckReadWord
import Proofs.QuicOnAckRISCV64RequestSites
import Proofs.QuicOnAckRISCV64Prologue

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

structure Active (l : Load .linuxRV) (a : Invocation) (q : Request) (t : RAMMachine) (i : Nat) (origin : RAMMachine := a.initial) : Prop where
  atSite : At (origin := origin) (a := a) l t i
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  ranges : HasWord t 19 a.b.ranges
  space : HasWord t 18 q.space
  count : HasWord t 20 q.count
  delay : HasWord t 21 q.delay
  connection : HasWord t 9 a.b.connection


def setupLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[(.read,b.request,8)]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[]⟩,
   ⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[(.read,b.request+24,8)]⟩]

theorem setupScope (e : Loaded l a) : Scoped .linuxRV a.b (setupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 752;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 752;have := (fw 30).2;omega) (fw 30).1 (singleAccess
      (x := (.read,a.b.request,8)) (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 752;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 752;have := (fw 34).2;omega) (fw 34).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (g.requestRead (d := 8) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 752;have := (fw 38).2;omega) (fw 38).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by change 40 + _ ≤ 752;have := (fw 40).2;omega) (fw 40).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (g.requestRead (d := 16) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 752;have := (fw 44).2;omega) (fw 44).1 (singleAccess
      (x := (.read,a.b.request+24,8)) (g.requestRead (d := 24) (n := 8) (by decide) (by decide)))) ?_
  exact .empty

theorem setup (e : Loaded l a)
    {q : Request} (input : Arguments a.b (bytes a a.initial) q) (c : Children RAMMachine) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (setupLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (saved a.initial) ∧
      Active l a q t 48 := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,ranges⟩ := prologue e c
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
    · simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide)
  have fit1 : (a.b.request).toNat+8 ≤ 2^64 :=
    by simpa using g.requestFit (d := 0) (by decide)
  have req1 : reg u1 .x11 = a.b.request := by
    change u1.regs.get? .x11 = some a.b.request at src1
    simp [reg,src1]
  have val1 : mappedBytes (mapping a u1) (a.b.request) 8 = BitVec.ofNat 64 a.b.conn :=
    (mappedWord fit1 rfl).trans ((bank.arguments g input).conn)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 11) (dst := 9) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 0 rfl (a.b.request) (by change a.b.request+0 = _;simp) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 9 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[(.read,reg u1 .x11,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,req1] at r1
  have h2 : HasWord u2 9 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have ar : HasWord u2 25 a.b.arena := by
    apply HasWord.regKeep _ (by decide)
    exact h1
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 ar rfl
  rw [show BitVec.ofNat 64 a.b.conn + a.b.arena = a.b.connection by rw [BitVec.add_comm];rfl] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 9 (a.b.connection)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 11 a.b.request := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd3 : canRead a.b (a.b.request+8) 8 :=
    ⟨by decide,g.requestAlign (d := 8) (by decide) (by decide),
      g.requestRead (d := 8) (by decide) (by decide)⟩
  have fit3 : (a.b.request+8).toNat+8 ≤ 2^64 := g.requestFit (d := 8) (by decide)
  have req3 : reg u3 .x11 = a.b.request := by
    change u3.regs.get? .x11 = some a.b.request at src3
    simp [reg,src3]
  have val3 : mappedBytes (mapping a u3) (a.b.request+8) 8 = q.space :=
    (mappedWord fit3 rfl).trans (bank.arguments g input).space
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 11) (dst := 18) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 8 rfl (a.b.request+8) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 18 q.space
  change At (a := a) l u4 38 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[(.read,reg u3 .x11+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,req3] at r3
  have h4 : HasWord u4 18 q.space := word_set (validReg _ (by decide)) _
  have ar4 : HasWord u4 12 a.b.ranges := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact ranges
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 12) (dst := 19) (by decide +kernel)
    (inst38 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ar4 rfl
  rw [show (0 : Address) + (a.b.ranges) = a.b.ranges by simp] at mv4 p5
  let u5 := regStep l.actualEntry 38 u4 19 (a.b.ranges)
  change At (a := a) l u5 40 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 19 (a.b.ranges) := word_set (validReg _ (by decide)) _
  have src5 : HasWord u5 11 a.b.request := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd5 : canRead a.b (a.b.request+16) 8 :=
    ⟨by decide,g.requestAlign (d := 16) (by decide) (by decide),
      g.requestRead (d := 16) (by decide) (by decide)⟩
  have fit5 : (a.b.request+16).toNat+8 ≤ 2^64 := g.requestFit (d := 16) (by decide)
  have req5 : reg u5 .x11 = a.b.request := by
    change u5.regs.get? .x11 = some a.b.request at src5
    simp [reg,src5]
  have val5 : mappedBytes (mapping a u5) (a.b.request+16) 8 = q.count :=
    (mappedWord fit5 rfl).trans (bank.arguments g input).count
  obtain ⟨mv5,p6⟩ := one_load8 e p5 (src := 11) (dst := 20) (by decide +kernel)
    (inst40 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src5 16 rfl (a.b.request+16) rfl rd5 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val5] at mv5 p6
  let u6 := regStep l.actualEntry 40 u5 20 q.count
  change At (a := a) l u6 44 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 40,
    fetchWidth (address l.actualEntry 40) 40,[(.read,reg u5 .x11+16,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,req5] at r5
  have h6 : HasWord u6 20 q.count := word_set (validReg _ (by decide)) _
  have src6 : HasWord u6 11 a.b.request := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd6 : canRead a.b (a.b.request+24) 8 :=
    ⟨by decide,g.requestAlign (d := 24) (by decide) (by decide),
      g.requestRead (d := 24) (by decide) (by decide)⟩
  have fit6 : (a.b.request+24).toNat+8 ≤ 2^64 := g.requestFit (d := 24) (by decide)
  have req6 : reg u6 .x11 = a.b.request := by
    change u6.regs.get? .x11 = some a.b.request at src6
    simp [reg,src6]
  have val6 : mappedBytes (mapping a u6) (a.b.request+24) 8 = q.delay :=
    (mappedWord fit6 rfl).trans (bank.arguments g input).delay
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 11) (dst := 21) (by decide +kernel)
    (inst44 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src6 24 rfl (a.b.request+24) rfl rd6 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val6] at mv6 p7
  let u7 := regStep l.actualEntry 44 u6 21 q.delay
  change At (a := a) l u7 48 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 44,
    fetchWidth (address l.actualEntry 44) 44,[(.read,reg u6 .x11+24,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,req6] at r6
  have h7 : HasWord u7 21 q.delay := word_set (validReg _ (by decide)) _
  refine ⟨u0,u7,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),bank,p7,?_,?_,?_,?_,?_,h7,?_⟩
  · iterate 7 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h1
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h5
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h4
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h6
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h3

end Quic.OnAck.RISCV64
