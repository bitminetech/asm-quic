import Proofs.QuicAppFramesReadWord
import Proofs.QuicAppFramesRISCV64InputSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def prepareLog0 (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[(.read,b.request,8)]⟩,
   ⟨address b.entry 42,fetchWidth (address b.entry 42) 42,[]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[(.read,b.request+24,8)]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 64,fetchWidth (address b.entry 64) 64,[]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[(.write,cell .linuxRV b 120,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareLog0 a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 774;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 774;have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 774;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 774;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 774;have := (fw 38).2;omega) (fw 38).1 (singleAccess (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by change 42 + _ ≤ 774;have := (fw 42).2;omega) (fw 42).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 46)
    (by change 46 + _ ≤ 774;have := (fw 46).2;omega) (fw 46).1 (singleAccess (x := (.read,a.b.request+24,8)) (show reads .linuxRV a.b (a.b.request+24) 8 from .inr (.inl (by simpa using g.requestRead (d := 24) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 774;have := (fw 50).2;omega) (fw 50).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 774;have := (fw 54).2;omega) (fw 54).1 (singleAccess (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 774;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 774;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by change 64 + _ ≤ 774;have := (fw 64).2;omega) (fw 64).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 774;have := (fw 66).2;omega) (fw 66).1 (singleAccess (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  exact .empty

def controlSlots (a : Invocation) := (120,(8 : Address)) :: dataSlots a
def prepareLog (b : Buffers) := initLog b ++ prepareLog0 b

theorem prepare (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (prepareLog a.b).map Observation.step)
      a.initial t ∧ Active l a t 68 0 ∧
        Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (controlSlots a) := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,packet,output,report⟩ := prologue e c
  have g := e.geometry
  have arg0 : HasWord u0 10 (a.b.arena) := by
    exact arena
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg0 rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena
    by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 (a.b.arena)
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 25 (a.b.arena) := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u1 12 (a.b.packet) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact packet
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 12) (dst := 21) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg1 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet
    by simp] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 21 (a.b.packet)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 21 (a.b.packet) := word_set (validReg _ (by decide)) _
  have arg2 : HasWord u2 14 (a.b.report) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact report
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 14) (dst := 26) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg2 rfl
  rw [show (0 : Address) + (a.b.report) = a.b.report
    by simp] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 26 (a.b.report)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 26 (a.b.report) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 11 (a.b.request) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact request
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 11) (dst := 24) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src3 8 rfl
  let u4 := regStep l.actualEntry 34 u3 24 (a.b.request+8)
  change At (a := a) l u4 38 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 24 (a.b.request+8) := word_set (validReg _ (by decide)) _
  have src4 : HasWord u4 11 (a.b.request) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd4 : canRead a.b (a.b.request) 8 := by
    have ok := g.requestRead (d := 0) (by decide)
    have al := g.requestAligned (d := 0) (by decide) (by decide)
    simp at ok al
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit4 : (a.b.request).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have req4 : reg u4 .x11 = a.b.request := by
    change u4.regs.get? .x11 = some a.b.request at src4
    simp [reg,src4]
  have val4 : mappedBytes (mapping a u4) (a.b.request) 8 = BitVec.ofNat 64 a.b.connOffset :=
    (mappedWord fit4 rfl).trans (bank.conn g e.fields (mappedWord fit4 rfl))
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 11) (dst := 5) (by decide +kernel)
    (inst38 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src4 0 rfl (a.b.request) (by change a.b.request + 0 = _;simp) rd4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 38 u4 5 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u5 42 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[(.read,reg u4 .x11,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,req4] at r4
  have h5 : HasWord u5 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have src5 : HasWord u5 25 (a.b.arena) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h1
  have arg5 : HasWord u5 5 (BitVec.ofNat 64 a.b.connOffset) := by
    exact h5
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 25) (rhs := 5) (dst := 9) (by decide +kernel)
    (inst42 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src5 arg5 rfl
  let u6 := regStep l.actualEntry 42 u5 9 (a.b.connection)
  change At (a := a) l u6 46 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 42,
    fetchWidth (address l.actualEntry 42) 42,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src6 : HasWord u6 11 (a.b.request) := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd6 : canRead a.b (a.b.request+24) 8 := by
    have ok := g.requestRead (d := 24) (by decide)
    have al := g.requestAligned (d := 24) (by decide) (by decide)
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit6 : (a.b.request+24).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 24) (by decide))
  have req6 : reg u6 .x11 = a.b.request := by
    change u6.regs.get? .x11 = some a.b.request at src6
    simp [reg,src6]
  have val6 : mappedBytes (mapping a u6) (a.b.request+24) 8 = BitVec.ofNat 64 a.b.q.skip :=
    (mappedWord fit6 rfl).trans (bank.skip g e.fields (mappedWord fit6 rfl))
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 11) (dst := 5) (by decide +kernel)
    (inst46 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src6 24 rfl (a.b.request+24) rfl rd6 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val6] at mv6 p7
  let u7 := regStep l.actualEntry 46 u6 5 (BitVec.ofNat 64 a.b.q.skip)
  change At (a := a) l u7 50 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 46,
    fetchWidth (address l.actualEntry 46) 46,[(.read,reg u6 .x11+24,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,req6] at r6
  have h7 : HasWord u7 5 (BitVec.ofNat 64 a.b.q.skip) := word_set (validReg _ (by decide)) _
  have src7 : HasWord u7 13 (a.b.output) := by
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact output
  have arg7 : HasWord u7 5 (BitVec.ofNat 64 a.b.q.skip) := by
    exact h7
  obtain ⟨mv7,p8⟩ := one_add e p7 (lhs := 13) (rhs := 5) (dst := 19) (by decide +kernel)
    (inst50 u7 (e.controls _ p7.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src7 arg7 rfl
  let u8 := regStep l.actualEntry 50 u7 19 (a.b.cursor)
  change At (a := a) l u8 54 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 19 (a.b.cursor) := word_set (validReg _ (by decide)) _
  have src8 : HasWord u8 11 (a.b.request) := by
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd8 : canRead a.b (a.b.request+16) 8 := by
    have ok := g.requestRead (d := 16) (by decide)
    have al := g.requestAligned (d := 16) (by decide) (by decide)
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit8 : (a.b.request+16).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have req8 : reg u8 .x11 = a.b.request := by
    change u8.regs.get? .x11 = some a.b.request at src8
    simp [reg,src8]
  have val8 : mappedBytes (mapping a u8) (a.b.request+16) 8 = BitVec.ofNat 64 a.b.q.room :=
    (mappedWord fit8 rfl).trans (bank.room g e.fields (mappedWord fit8 rfl))
  obtain ⟨mv8,p9⟩ := one_load8 e p8 (src := 11) (dst := 5) (by decide +kernel)
    (inst54 u8 (e.controls _ p8.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src8 16 rfl (a.b.request+16) rfl rd8 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val8] at mv8 p9
  let u9 := regStep l.actualEntry 54 u8 5 (BitVec.ofNat 64 a.b.q.room)
  change At (a := a) l u9 58 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[(.read,reg u8 .x11+16,8)]⟩] u8 u9 at r8
  rw [← e.located.entry,req8] at r8
  have h9 : HasWord u9 5 (BitVec.ofNat 64 a.b.q.room) := word_set (validReg _ (by decide)) _
  have src9 : HasWord u9 19 (a.b.cursor) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h8
  have arg9 : HasWord u9 5 (BitVec.ofNat 64 a.b.q.room) := by
    exact h9
  obtain ⟨mv9,p10⟩ := one_add e p9 (lhs := 19) (rhs := 5) (dst := 20) (by decide +kernel)
    (inst58 u9 (e.controls _ p9.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src9 arg9 rfl
  let u10 := regStep l.actualEntry 58 u9 20 (a.b.atByte a.b.q.room)
  change At (a := a) l u10 62 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have h10 : HasWord u10 20 (a.b.atByte a.b.q.room) := word_set (validReg _ (by decide)) _
  have arg10 : HasWord u10 19 (a.b.cursor) := by
    exact h8.regKeep (by decide) |>.regKeep (by decide)
  obtain ⟨mv10,p11⟩ := one_add e p10 (lhs := 0) (rhs := 19) (dst := 27) (by decide +kernel)
    (inst62 u10 (e.controls _ p10.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg10 rfl
  rw [show (0 : Address) + (a.b.cursor) = a.b.cursor
    by simp] at mv10 p11
  let u11 := regStep l.actualEntry 62 u10 27 (a.b.cursor)
  change At (a := a) l u11 64 at p11
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[]⟩] u10 u11 at r10
  rw [← e.located.entry] at r10
  have h11 : HasWord u11 27 (a.b.cursor) := word_set (validReg _ (by decide)) _
  obtain ⟨mv11,p12⟩ := one_addi e p11 (src := 0) (dst := 5) (by decide +kernel)
    (inst64 u11 (e.controls _ p11.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u12 := regStep l.actualEntry 64 u11 5 8
  change At (a := a) l u12 66 at p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 64,fetchWidth (address l.actualEntry 64) 64,[]⟩] u11 u12 at r11
  rw [← e.located.entry] at r11
  have top : HasWord u12 2 (a.b.fp .linuxRV) := by
    iterate 12 (apply HasWord.regKeep _ (by decide))
    exact sp
  have cap : HasWord u12 5 8 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv12,p13⟩ := one_store8 e p12 (base := 2) (src := 5) (by decide +kernel)
    (inst66 u12 (e.controls _ p12.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) top cap 120 rfl rfl slot.1 slot.1.2.1
  let u13 := storeStep l.actualEntry 66 u12 (a.physical (cell .linuxRV a.b 120)) 8 ((8 : Address).setWidth (8*8))
  change At (a := a) l u13 68 at p13
  have r12 := mv12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 66,fetchWidth (address l.actualEntry 66) 66,
    [(.write,reg u12 .x2+120,8)]⟩] u12 u13 at r12
  rw [← e.located.entry,reg2 top] at r12
  have mem := slot_store (off := 66) (w := 8) (s := u12) e slot
  have bank13 := bank.push (i := 120) (w := 8) g (by decide) (by decide) (by simp [saved]) mem
  have tail : Path engine .linuxRV a.b (prepareLog0 a.b) u0 u13 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append
      (r7.append (r8.append (r9.append (r10.append (r11.append r12)))))))))))
  refine ⟨u13,?_,⟨p13,top.storeKeep,?_,?_,?_,?_,?_,?_,?_,?_⟩,bank13⟩
  · unfold prepareLog
    rw [List.map_append]
    exact .append beg (.block tail (prepareScope e))
  · apply HasWord.storeKeep
    iterate 11 (apply HasWord.regKeep _ (by decide))
    exact h1
  · apply HasWord.storeKeep
    iterate 10 (apply HasWord.regKeep _ (by decide))
    exact h2
  · apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h6
  · apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    simpa [Buffers.atByte] using h8
  · apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h10
  · apply HasWord.storeKeep
    iterate 9 (apply HasWord.regKeep _ (by decide))
    exact h3
  · apply HasWord.storeKeep
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact h4
  · apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h11

end Quic.AppFrames.RISCV64
