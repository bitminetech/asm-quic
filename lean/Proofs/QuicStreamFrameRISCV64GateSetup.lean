import Proofs.QuicStreamFrameReadWord
import Proofs.QuicStreamFrameRISCV64GateSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def gateSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[(.read,b.request+32,8)]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[]⟩,
   ⟨address b.entry 52,fetchWidth (address b.entry 52) 52,[(.write,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨address b.entry 60,fetchWidth (address b.entry 60) 60,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 64,fetchWidth (address b.entry 64) 64,[]⟩]

theorem gateSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (gateSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 40)
    (by change 40 + _ ≤ 424;have := (fw 40).2;omega) (fw 40).1 (singleAccess
      (x := (.read,a.b.request+32,8)) (show reads .linuxRV a.b (a.b.request+32) 8 from
      .inr (.inr (.inl (g.requestRead (d := 32) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 424;have := (fw 44).2;omega) (fw 44).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 46)
    (by change 46 + _ ≤ 424;have := (fw 46).2;omega) (fw 46).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 424;have := (fw 50).2;omega) (fw 50).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by change 52 + _ ≤ 424;have := (fw 52).2;omega) (fw 52).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 224,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 224) 8 from
      .inr (.inr (.inr (g.frameWord (off := 224) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 424;have := (fw 54).2;omega) (fw 54).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by change 56 + _ ≤ 424;have := (fw 56).2;omega) (fw 56).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by change 60 + _ ≤ 424;have := (fw 60).2;omega) (fw 60).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 424;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by change 64 + _ ≤ 424;have := (fw 64).2;omega) (fw 64).1 noAccess) ?_
  exact .empty

structure BeforeGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  pc : At (a := a) l t 66
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
    ((224,1)::saved a.initial)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  stream : HasWord t 18 (a.b.stream)
  request : HasWord t 20 (a.b.request)
  packet : HasWord t 21 (a.b.packet)
  output : HasWord t 19 (a.b.output)
  report : HasWord t 23 (a.b.report)
  connection : HasWord t 9 (a.b.connection)
  space : HasWord t 24 (a.b.request + 40)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (a.b.request + 40)
  arg3 : HasWord t 13 (cell .linuxRV a.b 224)
  arg4 : HasWord t 14 (cell .linuxRV a.b 232)

def gatePrefix (b : Buffers) : List Event :=
  initLog b ++ moveLog b ++ gateSetupLog b

theorem gateSetup (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (gatePrefix a.b).map Observation.step)
      a.initial t ∧ BeforeGate l a t := by
  obtain ⟨u0,beg,p0,bank,sp,arena,stream,request,packet,output,report⟩ := moveArguments e c
  have g := e.geometry
  have valid : (a.b.request+32).toNat+8 ≤ 2^64 :=
    subvalid g.args (g.requestRead (d := 32) (by decide))
  have rd : canRead a.b (a.b.request+32) 8 :=
    ⟨by decide,g.requestAligned (d := 32) (by decide) (by decide),
      .inr (.inr (.inl (g.requestRead (d := 32) (by decide))))⟩
  have req : reg u0 .x20 = a.b.request := by
    change u0.regs.get? .x20 = some a.b.request at request
    simp [reg,request]
  have value : mappedBytes (mapping a u0) (a.b.request+32) 8 = BitVec.ofNat 64 a.b.connOffset :=
    (mappedWord valid rfl).trans (bank.conn g e.fields (mappedWord valid rfl))
  have slot := wordSlot g (d := 224) (by decide) (by decide)
  have src0 : HasWord u0 20 (a.b.request) := by
    exact request
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 20) (dst := 9) (by decide +kernel)
    (inst40 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 32 rfl (a.b.request+32) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 40 u0 9 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u1 44 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 40,
    fetchWidth (address l.actualEntry 40) 40,[(.read,reg u0 .x20+32,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,req] at r0
  have h1 : HasWord u1 9 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 9 (BitVec.ofNat 64 a.b.connOffset) := by
    exact h1
  have base : HasWord u1 25 a.b.arena := by
    apply HasWord.regKeep _ (by decide)
    exact arena
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst44 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src1 base rfl
  rw [show BitVec.ofNat 64 a.b.connOffset + a.b.arena = a.b.connection from BitVec.add_comm _ _] at mv1 p2
  let u2 := regStep l.actualEntry 44 u1 9 (a.b.connection)
  change At (a := a) l u2 46 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 44,
    fetchWidth (address l.actualEntry 44) 44,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src2 : HasWord u2 20 (a.b.request) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact request
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 20) (dst := 24) (by decide +kernel)
    (inst46 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src2 40 rfl
  let u3 := regStep l.actualEntry 46 u2 24 (a.b.request+40)
  change At (a := a) l u3 50 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 46,
    fetchWidth (address l.actualEntry 46) 46,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 24 (a.b.request+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 0) (dst := 5) (by decide +kernel)
    (inst50 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u4 := regStep l.actualEntry 50 u3 5 (1)
  change At (a := a) l u4 52 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 5 (1) := word_set (validReg _ (by decide)) _
  have src4 : HasWord u4 2 (a.b.fp .linuxRV) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 2) (src := 5) (by decide +kernel)
    (inst52 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 1 (cell .linuxRV a.b 224) src4 h4 224 rfl rfl slot.1 slot.1.2.1
  let u5 := storeStep l.actualEntry 52 u4 (a.physical (cell .linuxRV a.b 224)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u5 54 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 52,
    fetchWidth (address l.actualEntry 52) 52,[(.write,reg u4 .x2+224,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,reg2 src4] at r4
  have mem := slot_store (off := 52) (w := 1) (s := u4) e slot
  have bank1 := bank.push (i := 224) (w := 1) g (by decide) (by decide)
    (by simp [saved]) mem
  have src5 : HasWord u5 9 (a.b.connection) := by
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h2
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst54 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src5 rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv5 p6
  let u6 := regStep l.actualEntry 54 u5 10 (a.b.connection)
  change At (a := a) l u6 56 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src6 : HasWord u6 21 (a.b.packet) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact packet
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 21) (dst := 11) (by decide +kernel)
    (inst56 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src6 40 rfl
  let u7 := regStep l.actualEntry 56 u6 11 (a.b.packet+40)
  change At (a := a) l u7 60 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 56,
    fetchWidth (address l.actualEntry 56) 56,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  have src7 : HasWord u7 24 (a.b.request+40) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h3
  obtain ⟨mv7,p8⟩ := one_add e p7 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst60 u7 (e.controls _ p7.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src7 rfl
  rw [show (0 : Address) + (a.b.request+40) = a.b.request+40 by simp] at mv7 p8
  let u8 := regStep l.actualEntry 60 u7 12 (a.b.request+40)
  change At (a := a) l u8 62 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 60,
    fetchWidth (address l.actualEntry 60) 60,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 12 (a.b.request+40) := word_set (validReg _ (by decide)) _
  have src8 : HasWord u8 2 (a.b.fp .linuxRV) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp
  obtain ⟨mv8,p9⟩ := one_addi e p8 (src := 2) (dst := 13) (by decide +kernel)
    (inst62 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src8 224 rfl
  let u9 := regStep l.actualEntry 62 u8 13 (cell .linuxRV a.b 224)
  change At (a := a) l u9 64 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have h9 : HasWord u9 13 (cell .linuxRV a.b 224) := word_set (validReg _ (by decide)) _
  have src9 : HasWord u9 2 (a.b.fp .linuxRV) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp
  obtain ⟨mv9,p10⟩ := one_addi e p9 (src := 2) (dst := 14) (by decide +kernel)
    (inst64 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src9 232 rfl
  let u10 := regStep l.actualEntry 64 u9 14 (cell .linuxRV a.b 232)
  change At (a := a) l u10 66 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 64,
    fetchWidth (address l.actualEntry 64) 64,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have h10 : HasWord u10 14 (cell .linuxRV a.b 232) := word_set (validReg _ (by decide)) _
  have tail : Path engine .linuxRV a.b (gateSetupLog a.b) u0 u10 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))))
  refine ⟨u10,?_,p10,bank1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h10⟩
  · unfold gatePrefix
    rw [List.map_append,List.map_append]
    exact .append beg (.block tail (gateSetupScope e))
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact arena
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact stream
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact request
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact packet
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact output
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact report
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h2
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h3
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h6
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h7
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h8
  · apply HasWord.regKeep _ (by decide)
    exact h9

end Quic.StreamFrame.RISCV64
