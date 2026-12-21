import Proofs.QuicStreamTellReadWord
import Proofs.QuicStreamTellRISCV64InputSites
import Proofs.QuicStreamTellRISCV64Prologue

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def prepareLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[(.read,b.request,8)]⟩,
   ⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 42,fetchWidth (address b.entry 42) 42,[]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[(.write,cell .linuxRV b 136,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 900;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 900;have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 900;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 900;have := (fw 34).2;omega) (fw 34).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by change 36 + _ ≤ 900;have := (fw 36).2;omega) (fw 36).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 900;have := (fw 38).2;omega) (fw 38).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by change 42 + _ ≤ 900;have := (fw 42).2;omega) (fw 42).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 900;have := (fw 44).2;omega) (fw 44).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by change 48 + _ ≤ 900;have := (fw 48).2;omega) (fw 48).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 136,8)) (g.cellWrite (i := 136) (by decide)))) ?_
  exact .empty

def staged (a : Invocation) :=
  (136, BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve) :: saved a.initial

theorem prepare (e : Loaded l a) (c : Children RAMMachine) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      At (a := a) l t 50 ∧ HasWord t 2 (a.b.fp .linuxRV) ∧
      HasWord t 25 a.b.arena ∧ HasWord t 26 a.b.actions ∧ HasWord t 24 a.b.freed ∧
      HasWord t 9 a.b.connection ∧ HasWord t 18 a.b.stream := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,actions,freed⟩ := prologue e c
  obtain ⟨input⟩ := e.fields
  have g := e.geometry
  have arg0 : HasWord u0 10 (a.b.arena) := by
    exact arena
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg0 rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 (a.b.arena)
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 25 (a.b.arena) := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u1 12 (a.b.actions) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact actions
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 12) (dst := 26) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg1 rfl
  rw [show (0 : Address) + (a.b.actions) = a.b.actions by simp] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 26 (a.b.actions)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 26 (a.b.actions) := word_set (validReg _ (by decide)) _
  have arg2 : HasWord u2 13 (a.b.freed) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact freed
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 13) (dst := 24) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg2 rfl
  rw [show (0 : Address) + (a.b.freed) = a.b.freed by simp] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 24 (a.b.freed)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 24 (a.b.freed) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 11 a.b.request := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd3 : canRead a.b (a.b.request) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 0) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))
  have fit3 : (a.b.request).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have req3 : reg u3 .x11 = a.b.request := by
    change u3.regs.get? .x11 = some a.b.request at src3
    simp [reg,src3]
  have val3 : mappedBytes (mapping a u3) (a.b.request) 8 = BitVec.ofNat 64 a.b.layout.conn :=
    (mappedWord fit3 rfl).trans (bank.conn g input)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 11) (dst := 9) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 0 rfl (a.b.request) (by change a.b.request+0 = _;simp) rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 9 (BitVec.ofNat 64 a.b.layout.conn)
  change At (a := a) l u4 36 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[(.read,reg u3 .x11,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,req3] at r3
  have h4 : HasWord u4 9 (BitVec.ofNat 64 a.b.layout.conn) := word_set (validReg _ (by decide)) _
  have arg4 : HasWord u4 25 (a.b.arena) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst36 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h4 arg4 rfl
  rw [show (BitVec.ofNat 64 a.b.layout.conn) + a.b.arena = a.b.connection by rw [BitVec.add_comm];rfl] at mv4 p5
  let u5 := regStep l.actualEntry 36 u4 9 (a.b.connection)
  change At (a := a) l u5 38 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 36,
    fetchWidth (address l.actualEntry 36) 36,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src5 : HasWord u5 11 a.b.request := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd5 : canRead a.b (a.b.request+8) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 8) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))
  have fit5 : (a.b.request+8).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have req5 : reg u5 .x11 = a.b.request := by
    change u5.regs.get? .x11 = some a.b.request at src5
    simp [reg,src5]
  have val5 : mappedBytes (mapping a u5) (a.b.request+8) 8 = BitVec.ofNat 64 a.b.layout.stream :=
    (mappedWord fit5 rfl).trans (bank.slot g input)
  obtain ⟨mv5,p6⟩ := one_load8 e p5 (src := 11) (dst := 18) (by decide +kernel)
    (inst38 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src5 8 rfl (a.b.request+8) rfl rd5 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val5] at mv5 p6
  let u6 := regStep l.actualEntry 38 u5 18 (BitVec.ofNat 64 a.b.layout.stream)
  change At (a := a) l u6 42 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[(.read,reg u5 .x11+8,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,req5] at r5
  have h6 : HasWord u6 18 (BitVec.ofNat 64 a.b.layout.stream) := word_set (validReg _ (by decide)) _
  have arg6 : HasWord u6 25 (a.b.arena) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv6,p7⟩ := one_add e p6 (lhs := 18) (rhs := 25) (dst := 18) (by decide +kernel)
    (inst42 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h6 arg6 rfl
  rw [show (BitVec.ofNat 64 a.b.layout.stream) + a.b.arena = a.b.stream by rw [BitVec.add_comm];rfl] at mv6 p7
  let u7 := regStep l.actualEntry 42 u6 18 (a.b.stream)
  change At (a := a) l u7 44 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 42,
    fetchWidth (address l.actualEntry 42) 42,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 18 (a.b.stream) := word_set (validReg _ (by decide)) _
  have src7 : HasWord u7 11 a.b.request := by
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd7 : canRead a.b (a.b.request+16) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 16) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))
  have fit7 : (a.b.request+16).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have req7 : reg u7 .x11 = a.b.request := by
    change u7.regs.get? .x11 = some a.b.request at src7
    simp [reg,src7]
  have val7 : mappedBytes (mapping a u7) (a.b.request+16) 8 = BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve :=
    (mappedWord fit7 rfl).trans (bank.reserve g)
  obtain ⟨mv7,p8⟩ := one_load8 e p7 (src := 11) (dst := 5) (by decide +kernel)
    (inst44 u7 (e.controls _ p7.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src7 16 rfl (a.b.request+16) rfl rd7 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val7] at mv7 p8
  let u8 := regStep l.actualEntry 44 u7 5 (BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve)
  change At (a := a) l u8 48 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 44,
    fetchWidth (address l.actualEntry 44) 44,[(.read,reg u7 .x11+16,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,req7] at r7
  have h8 : HasWord u8 5 (BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve) := word_set (validReg _ (by decide)) _
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := by
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact sp
  have slot := wordSlot g (d := 136) (by decide) (by decide)
  obtain ⟨mv8,p9⟩ := one_store8 e p8 (base := 2) (src := 5) (by decide +kernel)
    (inst48 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 136) sp8 h8 136 rfl rfl slot.1 slot.1.2.1
  let u9 := storeStep l.actualEntry 48 u8 (a.physical (cell .linuxRV a.b 136)) 8
    ((BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve).setWidth (8*8))
  change At (a := a) l u9 50 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 48,fetchWidth (address l.actualEntry 48) 48,
    [(.write,reg u8 .x2+136,8)]⟩] u8 u9 at r8
  rw [← e.located.entry,reg2 sp8] at r8
  have mem := slot_store (off := 48) (w := BitVec.ofNat 64 (readRequest a.b (bytes a a.initial)).reserve) (s := u8) e slot
  have done := bank.push (i := 136) g (by decide) (by decide) (by simp [saved]) mem
  refine ⟨u0,u9,beg,r0.append (r1.append (r2.append (r3.append (r4.append
    (r5.append (r6.append (r7.append r8))))))),done,p9,sp8.storeKeep,?_,?_,?_,?_,?_⟩
  · apply HasWord.storeKeep
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact h1
  · apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h2
  · apply HasWord.storeKeep
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact h3
  · apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h5
  · apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h7

end Quic.StreamTell.RISCV64
