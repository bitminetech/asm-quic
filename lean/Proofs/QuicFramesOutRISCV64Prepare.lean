import Proofs.QuicFramesOutRISCV64Active

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def prepareLog0 (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[(.read,b.request,8)]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[]⟩,
   ⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[]⟩,
   ⟨address b.entry 42,fetchWidth (address b.entry 42) 42,[(.read,b.packet+32,8)]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[]⟩,
   ⟨address b.entry 52,fetchWidth (address b.entry 52) 52,[]⟩,
   ⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩]

theorem prepareScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareLog0 a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28) (by change 28 + _ ≤ 1012;have := (fw 28).2;omega) (fw 28).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 30) (by change 30 + _ ≤ 1012;have := (fw 30).2;omega) (fw 30).1
    (singleAccess (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 32) (by change 32 + _ ≤ 1012;have := (fw 32).2;omega) (fw 32).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 34) (by change 34 + _ ≤ 1012;have := (fw 34).2;omega) (fw 34).1
    (singleAccess (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 38) (by change 38 + _ ≤ 1012;have := (fw 38).2;omega) (fw 38).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (by change 40 + _ ≤ 1012;have := (fw 40).2;omega) (fw 40).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 42) (by change 42 + _ ≤ 1012;have := (fw 42).2;omega) (fw 42).1
    (singleAccess (x := (.read,a.b.packet+32,8)) (show reads .linuxRV a.b (a.b.packet+32) 8 from .inr (.inr (.inl g.packetID))))) ?_
  refine Scoped.cons (g.observed (d := 46) (by change 46 + _ ≤ 1012;have := (fw 46).2;omega) (fw 46).1
    (singleAccess (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 50) (by change 50 + _ ≤ 1012;have := (fw 50).2;omega) (fw 50).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (by change 52 + _ ≤ 1012;have := (fw 52).2;omega) (fw 52).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (by change 56 + _ ≤ 1012;have := (fw 56).2;omega) (fw 56).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 58) (by change 58 + _ ≤ 1012;have := (fw 58).2;omega) (fw 58).1
    noAccess) ?_
  exact .empty

def prepareLog (b : Buffers) := initLog b ++ prepareLog0 b

theorem prepare (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (prepareLog a.b).map Observation.step)
      a.initial t ∧ Active l a t 60 0 ∧
        Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (dataSlots a) := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,packet,output,report⟩ := prologue e c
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
  have val3 : mappedBytes (mapping a u3) (a.b.request+8) 8 = BitVec.ofNat 64 a.b.spaceOffset :=
    (mappedWord fit3 rfl).trans (bank.space g e.fields (mappedWord fit3 rfl))
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 11) (dst := 24) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 8 rfl (a.b.request+8) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 24 (BitVec.ofNat 64 a.b.spaceOffset)
  change At (a := a) l u4 38 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[(.read,reg u3 .x11+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,req3] at r3
  have h4 : HasWord u4 24 (BitVec.ofNat 64 a.b.spaceOffset) := word_set (validReg _ (by decide)) _
  have src4 : HasWord u4 24 (BitVec.ofNat 64 a.b.spaceOffset) := by
    exact h4
  have arg4 : HasWord u4 25 (a.b.arena) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 24) (rhs := 25) (dst := 24) (by decide +kernel)
    (inst38 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src4 arg4 rfl
  rw [show (BitVec.ofNat 64 a.b.spaceOffset) + (a.b.arena) = a.b.sprec by rw [BitVec.add_comm,spaceAddress]] at mv4 p5
  let u5 := regStep l.actualEntry 38 u4 24 (a.b.sprec)
  change At (a := a) l u5 40 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 24 (a.b.sprec) := word_set (validReg _ (by decide)) _
  have arg5 : HasWord u5 12 (a.b.packet) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact packet
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 12) (dst := 21) (by decide +kernel)
    (inst40 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg5 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet by simp] at mv5 p6
  let u6 := regStep l.actualEntry 40 u5 21 (a.b.packet)
  change At (a := a) l u6 42 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 40,
    fetchWidth (address l.actualEntry 40) 40,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 21 (a.b.packet) := word_set (validReg _ (by decide)) _
  have src6 : HasWord u6 12 (a.b.packet) := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact packet
  have rd6 : canRead a.b (a.b.packet+32) 8 := by
    refine ⟨by decide,?_,?_⟩
    · exact g.packetAligned
    · exact .inr (.inr (.inl g.packetID))
  have fit6 : (a.b.packet+32).toNat+8 ≤ 2^64 := subvalid g.record g.packetID
  have req6 : reg u6 .x12 = a.b.packet := by
    change u6.regs.get? .x12 = some a.b.packet at src6
    simp [reg,src6]
  have val6 : mappedBytes (mapping a u6) (a.b.packet+32) 8 = BitVec.ofNat 64 a.b.space :=
    (mappedWord fit6 rfl).trans (bank.packetID g e.fields (mappedWord fit6 rfl))
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 12) (dst := 18) (by decide +kernel)
    (inst42 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src6 32 rfl (a.b.packet+32) rfl rd6 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val6] at mv6 p7
  let u7 := regStep l.actualEntry 42 u6 18 (BitVec.ofNat 64 a.b.space)
  change At (a := a) l u7 46 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 42,
    fetchWidth (address l.actualEntry 42) 42,[(.read,reg u6 .x12+32,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,req6] at r6
  have h7 : HasWord u7 18 (BitVec.ofNat 64 a.b.space) := word_set (validReg _ (by decide)) _
  have src7 : HasWord u7 11 (a.b.request) := by
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd7 : canRead a.b (a.b.request+16) 8 := by
    refine ⟨by decide,?_,?_⟩
    · simpa using g.requestAligned (d := 16) (by decide) (by decide)
    · exact .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))
  have fit7 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have req7 : reg u7 .x11 = a.b.request := by
    change u7.regs.get? .x11 = some a.b.request at src7
    simp [reg,src7]
  have val7 : mappedBytes (mapping a u7) (a.b.request+16) 8 = BitVec.ofNat 64 a.b.start :=
    (mappedWord fit7 rfl).trans (bank.startOffset g e.fields (mappedWord fit7 rfl))
  obtain ⟨mv7,p8⟩ := one_load8 e p7 (src := 11) (dst := 19) (by decide +kernel)
    (inst46 u7 (e.controls _ p7.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src7 16 rfl (a.b.request+16) rfl rd7 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val7] at mv7 p8
  let u8 := regStep l.actualEntry 46 u7 19 (BitVec.ofNat 64 a.b.start)
  change At (a := a) l u8 50 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 46,
    fetchWidth (address l.actualEntry 46) 46,[(.read,reg u7 .x11+16,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,req7] at r7
  have h8 : HasWord u8 19 (BitVec.ofNat 64 a.b.start) := word_set (validReg _ (by decide)) _
  have src8 : HasWord u8 19 (BitVec.ofNat 64 a.b.start) := by
    exact h8
  have arg8 : HasWord u8 13 (a.b.output) := by
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact output
  obtain ⟨mv8,p9⟩ := one_add e p8 (lhs := 19) (rhs := 13) (dst := 19) (by decide +kernel)
    (inst50 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src8 arg8 rfl
  rw [show (BitVec.ofNat 64 a.b.start) + (a.b.output) = a.b.cursor by rw [BitVec.add_comm];rfl] at mv8 p9
  let u9 := regStep l.actualEntry 50 u8 19 (a.b.cursor)
  change At (a := a) l u9 52 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have h9 : HasWord u9 19 (a.b.cursor) := word_set (validReg _ (by decide)) _
  have src9 : HasWord u9 13 (a.b.output) := by
    iterate 9 (apply HasWord.regKeep _ (by decide))
    exact output
  obtain ⟨mv9,p10⟩ := one_addi e p9 (src := 13) (dst := 20) (by decide +kernel)
    (inst52 u9 (e.controls _ p9.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src9 1184 rfl
  let u10 := regStep l.actualEntry 52 u9 20 (a.b.limit)
  change At (a := a) l u10 56 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 52,
    fetchWidth (address l.actualEntry 52) 52,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have h10 : HasWord u10 20 (a.b.limit) := word_set (validReg _ (by decide)) _
  have arg10 : HasWord u10 19 (a.b.cursor) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h9
  obtain ⟨mv10,p11⟩ := one_add e p10 (lhs := 0) (rhs := 19) (dst := 22) (by decide +kernel)
    (inst56 u10 (e.controls _ p10.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg10 rfl
  rw [show (0 : Address) + (a.b.cursor) = a.b.cursor by simp] at mv10 p11
  let u11 := regStep l.actualEntry 56 u10 22 (a.b.cursor)
  change At (a := a) l u11 58 at p11
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 56,
    fetchWidth (address l.actualEntry 56) 56,[]⟩] u10 u11 at r10
  rw [← e.located.entry] at r10
  have h11 : HasWord u11 22 (a.b.cursor) := word_set (validReg _ (by decide)) _
  have arg11 : HasWord u11 14 (a.b.report) := by
    iterate 11 (apply HasWord.regKeep _ (by decide))
    exact report
  obtain ⟨mv11,p12⟩ := one_add e p11 (lhs := 0) (rhs := 14) (dst := 23) (by decide +kernel)
    (inst58 u11 (e.controls _ p11.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg11 rfl
  rw [show (0 : Address) + (a.b.report) = a.b.report by simp] at mv11 p12
  let u12 := regStep l.actualEntry 58 u11 23 (a.b.report)
  change At (a := a) l u12 60 at p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u11 u12 at r11
  rw [← e.located.entry] at r11
  have h12 : HasWord u12 23 (a.b.report) := word_set (validReg _ (by decide)) _
  have tail : Path engine .linuxRV a.b (prepareLog0 a.b) u0 u12 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))))))
  refine ⟨u12,?_,⟨p12,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,bank⟩
  · unfold prepareLog
    rw [List.map_append]
    exact .append beg (.block tail (prepareScope e))
  · iterate 12 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 11 (apply HasWord.regKeep _ (by decide))
    exact h1
  · iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h6
  · iterate 9 (apply HasWord.regKeep _ (by decide))
    exact h3
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    simpa [Buffers.atByte] using h9
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h10
  · exact h12
  · iterate 7 (apply HasWord.regKeep _ (by decide))
    exact h5
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    exact h7
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h11

end Quic.FramesOut.RISCV64
