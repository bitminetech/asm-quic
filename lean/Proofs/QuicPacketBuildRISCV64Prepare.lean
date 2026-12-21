import Proofs.QuicPacketBuildRISCV64InputSites
import Proofs.QuicPacketBuildRISCV64Prologue

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def prepareLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[(.read,b.request,8)]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 42,fetchWidth (address b.entry 42) 42,[]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[]⟩]

theorem prepareScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 520;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 520;have := (fw 30).2;omega) (fw 30).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 520;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 520;have := (fw 34).2;omega) (fw 34).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 520;have := (fw 38).2;omega) (fw 38).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by change 42 + _ ≤ 520;have := (fw 42).2;omega) (fw 42).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 520;have := (fw 44).2;omega) (fw 44).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 46)
    (by change 46 + _ ≤ 520;have := (fw 46).2;omega) (fw 46).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) (g.cellWrite (i := 160) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by change 48 + _ ≤ 520;have := (fw 48).2;omega) (fw 48).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 520;have := (fw 50).2;omega) (fw 50).1 noAccess) ?_
  exact .empty

theorem prepare (e : Loaded l a) (c : Children RAMMachine) (k : SpaceID)
    (key : k.value = BitVec.ofNat 64 a.b.space) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b) s t ∧
      Active l a t 52 (BitVec.ofNat 64 a.b.start) ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (spaceSlots a k) ∧
      HasWord t 10 (spaceIn .linuxRV a.b) ∧ HasWord t 11 (spaceOut .linuxRV a.b) := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,output,packet⟩ := prologue e c
  have g := e.geometry
  have arg0 : HasWord u0 10 (a.b.arena) := by
    exact arena
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg0 rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 (a.b.arena)
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 25 (a.b.arena) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 11 (a.b.request) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd1 : canRead a.b (a.b.request) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 0) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))
  have fit1 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have req1 : reg u1 .x11 = a.b.request := by
    change u1.regs.get? .x11 = some a.b.request at src1
    simp [reg,src1]
  have val1 : mappedBytes (mapping a u1) (a.b.request) 8 = BitVec.ofNat 64 a.b.connOffset :=
    (mappedWord fit1 rfl).trans (bank.conn g e.fields (mappedWord fit1 rfl))
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 11) (dst := 9) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 0 rfl (a.b.request) (by change a.b.request+0 = _;simp) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 9 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[(.read,reg u1 .x11,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,req1] at r1
  have h2 : HasWord u2 9 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have src2 : HasWord u2 9 (BitVec.ofNat 64 a.b.connOffset) := by
    exact h2
  have arg2 : HasWord u2 25 (a.b.arena) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src2 arg2 rfl
  rw [show (BitVec.ofNat 64 a.b.connOffset) + (a.b.arena) = a.b.connection by rw [BitVec.add_comm];rfl] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 9 (a.b.connection)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 11 (a.b.request) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd3 : canRead a.b (a.b.request+8) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 8) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))
  have fit3 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have req3 : reg u3 .x11 = a.b.request := by
    change u3.regs.get? .x11 = some a.b.request at src3
    simp [reg,src3]
  have val3 : mappedBytes (mapping a u3) (a.b.request+8) 8 = BitVec.ofNat 64 a.b.space :=
    (mappedWord fit3 rfl).trans (bank.space g e.fields (mappedWord fit3 rfl))
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 11) (dst := 18) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 8 rfl (a.b.request+8) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 18 (BitVec.ofNat 64 a.b.space)
  change At (a := a) l u4 38 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[(.read,reg u3 .x11+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,req3] at r3
  have h4 : HasWord u4 18 (BitVec.ofNat 64 a.b.space) := word_set (validReg _ (by decide)) _
  have src4 : HasWord u4 11 (a.b.request) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd4 : canRead a.b (a.b.request+16) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 16) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))
  have fit4 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have req4 : reg u4 .x11 = a.b.request := by
    change u4.regs.get? .x11 = some a.b.request at src4
    simp [reg,src4]
  have val4 : mappedBytes (mapping a u4) (a.b.request+16) 8 = BitVec.ofNat 64 a.b.start :=
    (mappedWord fit4 rfl).trans (bank.startOffset g e.fields (mappedWord fit4 rfl))
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 11) (dst := 19) (by decide +kernel)
    (inst38 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src4 16 rfl (a.b.request+16) rfl rd4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 38 u4 19 (BitVec.ofNat 64 a.b.start)
  change At (a := a) l u5 42 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[(.read,reg u4 .x11+16,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,req4] at r4
  have h5 : HasWord u5 19 (BitVec.ofNat 64 a.b.start) := word_set (validReg _ (by decide)) _
  have arg5 : HasWord u5 12 (a.b.output) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact output
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 12) (dst := 20) (by decide +kernel)
    (inst42 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg5 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output by simp] at mv5 p6
  let u6 := regStep l.actualEntry 42 u5 20 (a.b.output)
  change At (a := a) l u6 44 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 42,
    fetchWidth (address l.actualEntry 42) 42,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 20 (a.b.output) := word_set (validReg _ (by decide)) _
  have arg6 : HasWord u6 13 (a.b.packet) := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact packet
  obtain ⟨mv6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 13) (dst := 21) (by decide +kernel)
    (inst44 u6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg6 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet by simp] at mv6 p7
  let u7 := regStep l.actualEntry 44 u6 21 (a.b.packet)
  change At (a := a) l u7 46 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 44,
    fetchWidth (address l.actualEntry 44) 44,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 21 (a.b.packet) := word_set (validReg _ (by decide)) _
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := by
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact sp
  have flag : HasWord u7 18 k.value := by
    rw [key]
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h4
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 2) (src := 18) (by decide +kernel)
    (inst46 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp7 flag 160 rfl rfl slot.1 slot.1.2.1
  let u8 := storeStep l.actualEntry 46 u7 (a.physical (cell .linuxRV a.b 160)) 8 (k.value.setWidth (8*8))
  change At (a := a) l u8 48 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 46,fetchWidth (address l.actualEntry 46) 46,
    [(.write,reg u7 .x2+160,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,reg2 sp7] at r7
  have mem := slot_store (off := 46) (w := k.value) (s := u7) e slot
  have pushed := bank.push (i := 160) (w := k.value) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := sp7.storeKeep
  obtain ⟨mv8,p9⟩ := one_addi e p8 (src := 2) (dst := 10) (by decide +kernel)
    (inst48 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp8 160 rfl
  let u9 := regStep l.actualEntry 48 u8 10 (cell .linuxRV a.b 160)
  change At (a := a) l u9 50 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 48,fetchWidth (address l.actualEntry 48) 48,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have inptr : HasWord u9 10 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  have sp9 : HasWord u9 2 (a.b.fp .linuxRV) := sp8.regKeep (by decide)
  obtain ⟨mv9,p10⟩ := one_addi e p9 (src := 2) (dst := 11) (by decide +kernel)
    (inst50 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp9 168 rfl
  let u10 := regStep l.actualEntry 50 u9 11 (cell .linuxRV a.b 168)
  change At (a := a) l u10 52 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,fetchWidth (address l.actualEntry 50) 50,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have outptr : HasWord u10 11 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u0,u10,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9))))))))),
    ⟨p10,sp9.regKeep (by decide),?_,?_,?_,?_,?_,?_⟩,pushed,inptr.regKeep (by decide),outptr⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h1
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    exact h7
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h3
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h5
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h6
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h4

end Quic.PacketBuild.RISCV64
