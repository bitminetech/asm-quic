import Proofs.QuicFrameAckWork
import Proofs.QuicFrameAckRISCV64RequestSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def held (a : Invocation) : Slots :=
  (232,a.b.packet)::(224,a.b.result)::saved a.initial

theorem CallFrame.protectedBytes {s : RAMMachine} (h : CallFrame a s) (e : Loaded l a)
    (v : Address) (hit : a.b.args.Contains v ∨ a.b.input.Contains v) :
    bytes a s v.toNat = bytes a a.initial v.toNat := by
  have same := h.ram _ (e.protectedCode _ (.inr hit))
  simp only [bytes,mappedBytesView,mappedRead,BitVec.ofNat_toNat,BitVec.setWidth_eq,same]

structure Active (l : Load .linuxRV) (a : Invocation) (q : Input) (t : RAMMachine) (i : Nat) : Prop where
  atSite : At (a := a) l t i
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 a.b.arena
  work : HasWord t 26 a.b.work
  space : HasWord t 20 q.space
  connection : HasWord t 9 a.b.connection
  ranges : HasWord t 21 (a.b.work+128)

def setupLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[(.read,b.request,8)]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 40,fetchWidth (address b.entry 40) 40,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 44,fetchWidth (address b.entry 44) 44,[(.write,workAt b 96,8)]⟩,
   ⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[(.write,workAt b 104,8)]⟩,
   ⟨address b.entry 52,fetchWidth (address b.entry 52) 52,[(.read,b.request+32,8)]⟩,
   ⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[(.write,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 60,fetchWidth (address b.entry 60) 60,[(.write,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩,
   ⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped .linuxRV a.b (setupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 536;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 536;have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 536;have := (fw 32).2;omega) (fw 32).1 (singleAccess
      (x := (.read,a.b.request,8)) (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 536;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by change 36 + _ ≤ 536;have := (fw 36).2;omega) (fw 36).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (by simpa using g.requestRead (d := 8) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by change 40 + _ ≤ 536;have := (fw 40).2;omega) (fw 40).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (by simpa using g.requestRead (d := 16) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by change 44 + _ ≤ 536;have := (fw 44).2;omega) (fw 44).1 (singleAccess
      (x := (.write,workAt a.b 96,8)) (show writes .linuxRV a.b (workAt a.b 96) 8 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by change 48 + _ ≤ 536;have := (fw 48).2;omega) (fw 48).1 (singleAccess
      (x := (.write,workAt a.b 104,8)) (show writes .linuxRV a.b (workAt a.b 104) 8 from
        .inr (.inl (g.workHit (d := 104) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by change 52 + _ ≤ 536;have := (fw 52).2;omega) (fw 52).1 (singleAccess
      (x := (.read,a.b.request+32,8)) (by simpa using g.requestRead (d := 32) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by change 56 + _ ≤ 536;have := (fw 56).2;omega) (fw 56).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 536;have := (fw 58).2;omega) (fw 58).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 224,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 224) 8 from
        .inr (.inr (.inr (g.frameWord (off := 224) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by change 60 + _ ≤ 536;have := (fw 60).2;omega) (fw 60).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 232,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 232) 8 from
        .inr (.inr (.inr (g.frameWord (off := 232) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 536;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 536;have := (fw 66).2;omega) (fw 66).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 536;have := (fw 68).2;omega) (fw 68).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 536;have := (fw 70).2;omega) (fw 70).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by change 72 + _ ≤ 536;have := (fw 72).2;omega) (fw 72).1 noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) {q : Input}
    (input : Arguments a.b (bytes a a.initial) q) (c : Children RAMMachine) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (setupLog a.b) s t ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t) (held a) [(104,0),(96,q.kind)] ∧
      HasWord t 10 a.b.packet ∧ HasWord t 11 (a.b.request+24) ∧ HasWord t 12 (a.b.work+64) ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      Active l a q t 76 := by
  obtain ⟨u0,beg,p0,bank,sp,arena,request,packet,work,result⟩ := prologue e c
  have g := e.geometry
  have args := bank.arguments g input
  have b0 := bank.working g (by
    intro i w mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    have fs : frame .linuxRV = 240 := by rfl
    rw [fs]; omega)
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) _ rfl arena rfl
  rw [show (0 : Address) + (a.b.arena) = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 (a.b.arena)
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 25 (a.b.arena) := word_set (validReg _ (by decide)) _
  have k1_13 : HasWord u1 13 (a.b.work) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact work
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 13) (dst := 26) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) _ rfl k1_13 rfl
  rw [show (0 : Address) + (a.b.work) = a.b.work by simp] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 26 (a.b.work)
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 26 (a.b.work) := word_set (validReg _ (by decide)) _
  have k2_11 : HasWord u2 11 (a.b.request) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact request
  have loc2 : reg u2 .x11 = a.b.request := by
    change u2.regs.get? .x11 = some (a.b.request) at k2_11
    simp [reg,k2_11]
  have rd2 : canRead a.b (a.b.request) 8 :=
    ⟨by decide,g.aligned _ (by simp),
      (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide))⟩
  have fit2 : (a.b.request).toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 0) (by decide)
  have val2 : mappedBytes (mapping a u2) (a.b.request) 8 = BitVec.ofNat 64 a.b.conn :=
    (mappedWord fit2 rfl).trans (args.conn)
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 11) (dst := 9) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ k2_11 0 rfl (a.b.request) (by change a.b.request+0 = _;simp) rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 9 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,
    fetchWidth (address l.actualEntry 32) 32,[(.read,reg u2 .x11,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,loc2] at r2
  have h3 : HasWord u3 9 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have k3_25 : HasWord u3 25 (a.b.arena) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (BitVec.ofNat 64 a.b.conn) _ h3 k3_25 rfl
  rw [show (BitVec.ofNat 64 a.b.conn : Address) + (a.b.arena) = a.b.connection by rw [BitVec.add_comm];rfl] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 9 (a.b.connection)
  change At (a := a) l u4 36 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have k4_11 : HasWord u4 11 (a.b.request) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact k2_11
  have loc4 : reg u4 .x11 = a.b.request := by
    change u4.regs.get? .x11 = some (a.b.request) at k4_11
    simp [reg,k4_11]
  have rd4 : canRead a.b (a.b.request+8) 8 :=
    ⟨by decide,g.requestAlign (d := 8) (by decide) (by decide),
      (by simpa using g.requestRead (d := 8) (n := 8) (by decide) (by decide))⟩
  have fit4 : (a.b.request+8).toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 8) (by decide)
  have val4 : mappedBytes (mapping a u4) (a.b.request+8) 8 = q.space :=
    (mappedWord fit4 rfl).trans (args.space)
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 11) (dst := 20) (by decide +kernel)
    (inst36 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ k4_11 8 rfl (a.b.request+8) rfl rd4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 36 u4 20 (q.space)
  change At (a := a) l u5 40 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 36,
    fetchWidth (address l.actualEntry 36) 36,[(.read,reg u4 .x11+8,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,loc4] at r4
  have h5 : HasWord u5 20 (q.space) := word_set (validReg _ (by decide)) _
  have k5_11 : HasWord u5 11 (a.b.request) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k4_11
  have loc5 : reg u5 .x11 = a.b.request := by
    change u5.regs.get? .x11 = some (a.b.request) at k5_11
    simp [reg,k5_11]
  have rd5 : canRead a.b (a.b.request+16) 8 :=
    ⟨by decide,g.requestAlign (d := 16) (by decide) (by decide),
      (by simpa using g.requestRead (d := 16) (n := 8) (by decide) (by decide))⟩
  have fit5 : (a.b.request+16).toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 16) (by decide)
  have val5 : mappedBytes (mapping a u5) (a.b.request+16) 8 = q.kind :=
    (mappedWord fit5 rfl).trans (args.kind)
  obtain ⟨mv5,p6⟩ := one_load8 e p5 (src := 11) (dst := 5) (by decide +kernel)
    (inst40 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ k5_11 16 rfl (a.b.request+16) rfl rd5 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val5] at mv5 p6
  let u6 := regStep l.actualEntry 40 u5 5 (q.kind)
  change At (a := a) l u6 44 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 40,
    fetchWidth (address l.actualEntry 40) 40,[(.read,reg u5 .x11+16,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,loc5] at r5
  have h6 : HasWord u6 5 (q.kind) := word_set (validReg _ (by decide)) _
  have k6_26 : HasWord u6 26 (a.b.work) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h2
  have loc6 : reg u6 .x26 = a.b.work := by
    change u6.regs.get? .x26 = some (a.b.work) at k6_26
    simp [reg,k6_26]
  have ok6 : canWrite a.b (workAt a.b 96) 8 ∧ (workAt a.b 96).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := 96) (by decide) (by decide),
      (show writes .linuxRV a.b (workAt a.b 96) 8 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide))))⟩,g.workFit (d := 96) (by decide)⟩
  let u7 := storeStep l.actualEntry 44 u6 (a.physical (workAt a.b 96)) 8
    ((q.kind : Address).setWidth (8*8))
  obtain ⟨mv6,p7⟩ := one_store8 e p6 (base := 26) (src := 5) (by decide +kernel)
    (inst44 u6 (e.controls _ p6.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (q.kind) (workAt a.b 96) k6_26 h6 96 rfl rfl ok6.1 ok6.1.2.1
  have m6 := slot_store (off := 44) (w := q.kind) (s := u6) e ok6
  have b1 := b0.workWrite g (i := 96) (by decide) (by simp) m6
  change At (a := a) l u7 48 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 44,
    fetchWidth (address l.actualEntry 44) 44,[(.write,reg u6 .x26+96,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,loc6] at r6
  have k7_26 : HasWord u7 26 (a.b.work) := by
    apply HasWord.storeKeep
    exact k6_26
  have loc7 : reg u7 .x26 = a.b.work := by
    change u7.regs.get? .x26 = some (a.b.work) at k7_26
    simp [reg,k7_26]
  have ok7 : canWrite a.b (workAt a.b 104) 8 ∧ (workAt a.b 104).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := 104) (by decide) (by decide),
      (show writes .linuxRV a.b (workAt a.b 104) 8 from
        .inr (.inl (g.workHit (d := 104) (by decide) (by decide))))⟩,g.workFit (d := 104) (by decide)⟩
  let u8 := storeStep l.actualEntry 48 u7 (a.physical (workAt a.b 104)) 8
    ((0 : Address).setWidth (8*8))
  obtain ⟨mv7,p8⟩ := one_store8 e p7 (base := 26) (src := 0) (by decide +kernel)
    (inst48 u7 (e.controls _ p7.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ (0) (workAt a.b 104) k7_26 rfl 104 rfl rfl ok7.1 ok7.1.2.1
  have m7 := slot_store (off := 48) (w := 0) (s := u7) e ok7
  have b2 := b1.workWrite g (i := 104) (by decide) (by simp) m7
  change At (a := a) l u8 52 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 48,
    fetchWidth (address l.actualEntry 48) 48,[(.write,reg u7 .x26+104,8)]⟩] u7 u8 at r7
  rw [← e.located.entry,loc7] at r7
  have k8_11 : HasWord u8 11 (a.b.request) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k5_11
  have loc8 : reg u8 .x11 = a.b.request := by
    change u8.regs.get? .x11 = some (a.b.request) at k8_11
    simp [reg,k8_11]
  have rd8 : canRead a.b (a.b.request+32) 8 :=
    ⟨by decide,g.requestAlign (d := 32) (by decide) (by decide),
      (by simpa using g.requestRead (d := 32) (n := 8) (by decide) (by decide))⟩
  have fit8 : (a.b.request+32).toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 32) (by decide)
  have same : wordAt (bytes a u8) (a.b.request+32) = wordAt (bytes a a.initial) (a.b.request+32) :=
    sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 32) (by change 32+8 ≤ 40;decide) (by decide))
      (fun x hit => p8.frame.protectedBytes e x (.inl hit))
  have val8 : mappedBytes (mapping a u8) (a.b.request+32) 8 = BitVec.ofNat 64 a.b.stop :=
    (mappedWord fit8 rfl).trans (same.trans input.stop)
  obtain ⟨mv8,p9⟩ := one_load8 e p8 (src := 11) (dst := 19) (by decide +kernel)
    (inst52 u8 (e.controls _ p8.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ k8_11 32 rfl (a.b.request+32) rfl rd8 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val8] at mv8 p9
  let u9 := regStep l.actualEntry 52 u8 19 (BitVec.ofNat 64 a.b.stop)
  change At (a := a) l u9 56 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 52,
    fetchWidth (address l.actualEntry 52) 52,[(.read,reg u8 .x11+32,8)]⟩] u8 u9 at r8
  rw [← e.located.entry,loc8] at r8
  have h9 : HasWord u9 19 (BitVec.ofNat 64 a.b.stop) := word_set (validReg _ (by decide)) _
  have k9_12 : HasWord u9 12 (a.b.packet) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact packet
  obtain ⟨mv9,p10⟩ := one_add e p9 (lhs := 19) (rhs := 12) (dst := 19) (by decide +kernel)
    (inst56 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (BitVec.ofNat 64 a.b.stop) _ h9 k9_12 rfl
  rw [show (BitVec.ofNat 64 a.b.stop : Address) + (a.b.packet) = a.b.packet+BitVec.ofNat 64 a.b.stop by rw [BitVec.add_comm]] at mv9 p10
  let u10 := regStep l.actualEntry 56 u9 19 (a.b.packet+BitVec.ofNat 64 a.b.stop)
  change At (a := a) l u10 58 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 56,
    fetchWidth (address l.actualEntry 56) 56,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have h10 : HasWord u10 19 (a.b.packet+BitVec.ofNat 64 a.b.stop) := word_set (validReg _ (by decide)) _
  have k10_2 : HasWord u10 2 (a.b.fp .linuxRV) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact sp
  have loc10 : reg u10 .x2 = a.b.fp .linuxRV := by
    change u10.regs.get? .x2 = some (a.b.fp .linuxRV) at k10_2
    simp [reg,k10_2]
  have k10_14 : HasWord u10 14 (a.b.result) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact result
  have ok10 := wordSlot (a := a) g (d := 224) (by decide) (by decide)
  let u11 := storeStep l.actualEntry 58 u10 (a.physical (cell .linuxRV a.b 224)) 8
    ((a.b.result : Address).setWidth (8*8))
  obtain ⟨mv10,p11⟩ := one_store8 e p10 (base := 2) (src := 14) (by decide +kernel)
    (inst58 u10 (e.controls _ p10.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (a.b.result) (cell .linuxRV a.b 224) k10_2 k10_14 224 rfl rfl ok10.1 ok10.1.2.1
  have m10 := slot_store (off := 58) (w := a.b.result) (s := u10) e ok10
  have b3 := b2.stackWrite g (i := 224) (by decide) (by simp [saved]) m10
  change At (a := a) l u11 60 at p11
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[(.write,reg u10 .x2+224,8)]⟩] u10 u11 at r10
  rw [← e.located.entry,loc10] at r10
  have k11_2 : HasWord u11 2 (a.b.fp .linuxRV) := by
    apply HasWord.storeKeep
    exact k10_2
  have loc11 : reg u11 .x2 = a.b.fp .linuxRV := by
    change u11.regs.get? .x2 = some (a.b.fp .linuxRV) at k11_2
    simp [reg,k11_2]
  have k11_12 : HasWord u11 12 (a.b.packet) := by
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k9_12
  have ok11 := wordSlot (a := a) g (d := 232) (by decide) (by decide)
  let u12 := storeStep l.actualEntry 60 u11 (a.physical (cell .linuxRV a.b 232)) 8
    ((a.b.packet : Address).setWidth (8*8))
  obtain ⟨mv11,p12⟩ := one_store8 e p11 (base := 2) (src := 12) (by decide +kernel)
    (inst60 u11 (e.controls _ p11.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (a.b.packet) (cell .linuxRV a.b 232) k11_2 k11_12 232 rfl rfl ok11.1 ok11.1.2.1
  have m11 := slot_store (off := 60) (w := a.b.packet) (s := u11) e ok11
  have b4 := b3.stackWrite g (i := 232) (by decide) (by simp [saved]) m11
  change At (a := a) l u12 62 at p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 60,
    fetchWidth (address l.actualEntry 60) 60,[(.write,reg u11 .x2+232,8)]⟩] u11 u12 at r11
  rw [← e.located.entry,loc11] at r11
  obtain ⟨mv12,p13⟩ := one_addi e p12 (src := 0) (dst := 21) (by decide +kernel)
    (inst62 u12 (e.controls _ p12.frame).2.2) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) rfl 128 rfl
  let u13 := regStep l.actualEntry 62 u12 21 (128)
  change At (a := a) l u13 66 at p13
  have r12 := mv12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[]⟩] u12 u13 at r12
  rw [← e.located.entry] at r12
  have h13 : HasWord u13 21 (128) := word_set (validReg _ (by decide)) _
  have k13_26 : HasWord u13 26 (a.b.work) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    exact k7_26
  obtain ⟨mv13,p14⟩ := one_add e p13 (lhs := 21) (rhs := 26) (dst := 21) (by decide +kernel)
    (inst66 u13 (e.controls _ p13.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (128) _ h13 k13_26 rfl
  rw [show (128 : Address) + (a.b.work) = a.b.work+128 by rw [BitVec.add_comm]] at mv13 p14
  let u14 := regStep l.actualEntry 66 u13 21 (a.b.work+128)
  change At (a := a) l u14 68 at p14
  have r13 := mv13.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 66,
    fetchWidth (address l.actualEntry 66) 66,[]⟩] u13 u14 at r13
  rw [← e.located.entry] at r13
  have h14 : HasWord u14 21 (a.b.work+128) := word_set (validReg _ (by decide)) _
  have k14_12 : HasWord u14 12 (a.b.packet) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    exact k11_12
  obtain ⟨mv14,p15⟩ := one_add e p14 (lhs := 0) (rhs := 12) (dst := 10) (by decide +kernel)
    (inst68 u14 (e.controls _ p14.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) _ rfl k14_12 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet by simp] at mv14 p15
  let u15 := regStep l.actualEntry 68 u14 10 (a.b.packet)
  change At (a := a) l u15 70 at p15
  have r14 := mv14.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,
    fetchWidth (address l.actualEntry 68) 68,[]⟩] u14 u15 at r14
  rw [← e.located.entry] at r14
  have h15 : HasWord u15 10 (a.b.packet) := word_set (validReg _ (by decide)) _
  have k15_11 : HasWord u15 11 (a.b.request) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact k8_11
  obtain ⟨mv15,p16⟩ := one_addi e p15 (src := 11) (dst := 11) (by decide +kernel)
    (inst70 u15 (e.controls _ p15.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.request) k15_11 24 rfl
  let u16 := regStep l.actualEntry 70 u15 11 (a.b.request+24)
  change At (a := a) l u16 72 at p16
  have r15 := mv15.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,
    fetchWidth (address l.actualEntry 70) 70,[]⟩] u15 u16 at r15
  rw [← e.located.entry] at r15
  have h16 : HasWord u16 11 (a.b.request+24) := word_set (validReg _ (by decide)) _
  have k16_26 : HasWord u16 26 (a.b.work) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact k13_26
  obtain ⟨mv16,p17⟩ := one_addi e p16 (src := 26) (dst := 12) (by decide +kernel)
    (inst72 u16 (e.controls _ p16.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.work) k16_26 64 rfl
  let u17 := regStep l.actualEntry 72 u16 12 (a.b.work+64)
  change At (a := a) l u17 76 at p17
  have r16 := mv16.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 72,
    fetchWidth (address l.actualEntry 72) 72,[]⟩] u16 u17 at r16
  rw [← e.located.entry] at r16
  have h17 : HasWord u17 12 (a.b.work+64) := word_set (validReg _ (by decide)) _
  have k17_10 : HasWord u17 10 (a.b.packet) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h15
  have k17_11 : HasWord u17 11 (a.b.request+24) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h16
  have k17_19 : HasWord u17 19 (a.b.packet+BitVec.ofNat 64 a.b.stop) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact h10
  have k17_2 : HasWord u17 2 (a.b.fp .linuxRV) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    exact k11_2
  have k17_25 : HasWord u17 25 (a.b.arena) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact k3_25
  have k17_26 : HasWord u17 26 (a.b.work) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k16_26
  have k17_20 : HasWord u17 20 (q.space) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h5
  have k17_9 : HasWord u17 9 (a.b.connection) := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h4
  have k17_21 : HasWord u17 21 (a.b.work+128) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h14
  exact ⟨u0,u17,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16)))))))))))))))),
    b4,k17_10,k17_11,h17,k17_19,p17,k17_2,k17_25,k17_26,k17_20,k17_9,k17_21⟩

end Quic.FrameAck.RISCV64
