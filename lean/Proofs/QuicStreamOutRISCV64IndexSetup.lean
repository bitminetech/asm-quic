import Proofs.QuicStreamOutIndex
import Proofs.QuicStreamOutReadWord
import Proofs.QuicStreamOutRISCV64IndexSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {origin : RAMMachine}

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x - y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

def indexSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[(.read,b.request,8)]⟩,
   ⟨address b.entry 42,fetchWidth (address b.entry 42) 42,[]⟩,
   ⟨address b.entry 46,fetchWidth (address b.entry 46) 46,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[(.read,b.request+32,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[(.read,b.request+24,8)]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 64,fetchWidth (address b.entry 64) 64,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[]⟩,
   ⟨address b.entry 74,fetchWidth (address b.entry 74) 74,[]⟩,
   ⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[]⟩]

theorem indexSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (indexSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 1040;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 1040;have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 1040;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 1040;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 1040;have := (fw 38).2;omega) (fw 38).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 0) (w := 8) (by change 0 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by change 42 + _ ≤ 1040;have := (fw 42).2;omega) (fw 42).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 46)
    (by change 46 + _ ≤ 1040;have := (fw 46).2;omega) (fw 46).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 8) (w := 8) (by change 8 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by change 48 + _ ≤ 1040;have := (fw 48).2;omega) (fw 48).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 1040;have := (fw 50).2;omega) (fw 50).1 (singleAccess
      (x := (.read,a.b.request+32,8)) (show reads .linuxRV a.b (a.b.request+32) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 32) (w := 8) (by change 32 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 1040;have := (fw 54).2;omega) (fw 54).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by change 56 + _ ≤ 1040;have := (fw 56).2;omega) (fw 56).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 1040;have := (fw 58).2;omega) (fw 58).1 (singleAccess
      (x := (.read,a.b.request+24,8)) (show reads .linuxRV a.b (a.b.request+24) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 24) (w := 8) (by change 24 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 1040;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by change 64 + _ ≤ 1040;have := (fw 64).2;omega) (fw 64).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 1040;have := (fw 68).2;omega) (fw 68).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 112) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 112) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 1040;have := (fw 70).2;omega) (fw 70).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 74)
    (by change 74 + _ ≤ 1040;have := (fw 74).2;omega) (fw 74).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by change 76 + _ ≤ 1040;have := (fw 76).2;omega) (fw 76).1 noAccess) ?_
  exact .empty

def indexSlots (a : Invocation) : List (Nat × Address) :=
  (112,BitVec.ofNat 64 a.b.streamOffset)::saved a.initial

structure BeforeIndex {l : Load .linuxRV} (a : Invocation) (t : RAMMachine) : Prop where
  atSite : At (a := a) l t 78
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (indexSlots a)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  stream : HasWord t 18 (a.b.stream)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.cursor)
  limit : HasWord t 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+16)
  start : HasWord t 27 (a.b.cursor)
  table : HasWord t 10 (tablePtr a.b)
  input : HasWord t 11 (indexInput .linuxRV a.b)
  output : HasWord t 12 (indexOutput .linuxRV a.b)

def indexPrefix (b : Buffers) : List Event :=
  initLog b ++ indexSetupLog b

theorem indexSetup (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (indexPrefix a.b).map Observation.step)
      a.initial t ∧ BeforeIndex (l := l) a t := by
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
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src3 16 rfl
  let u4 := regStep l.actualEntry 34 u3 24 (a.b.request+16)
  change At (a := a) l u4 38 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,
    fetchWidth (address l.actualEntry 34) 34,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 24 (a.b.request+16) := word_set (validReg _ (by decide)) _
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
  have val4 : mappedBytes (mapping a u4) (a.b.request) 8 = BitVec.ofNat 64 a.b.streamOffset :=
    (mappedWord fit4 rfl).trans (bank.offset g e.fields (mappedWord fit4 rfl))
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 11) (dst := 5) (by decide +kernel)
    (inst38 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src4 0 rfl (a.b.request) (by change a.b.request + 0 = _;simp) rd4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 38 u4 5 (BitVec.ofNat 64 a.b.streamOffset)
  change At (a := a) l u5 42 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,
    fetchWidth (address l.actualEntry 38) 38,[(.read,reg u4 .x11,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,req4] at r4
  have h5 : HasWord u5 5 (BitVec.ofNat 64 a.b.streamOffset) := word_set (validReg _ (by decide)) _
  have src5 : HasWord u5 25 (a.b.arena) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h1
  have arg5 : HasWord u5 5 (BitVec.ofNat 64 a.b.streamOffset) := by
    exact h5
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 25) (rhs := 5) (dst := 18) (by decide +kernel)
    (inst42 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src5 arg5 rfl
  let u6 := regStep l.actualEntry 42 u5 18 (a.b.stream)
  change At (a := a) l u6 46 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 42,
    fetchWidth (address l.actualEntry 42) 42,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 18 (a.b.stream) := word_set (validReg _ (by decide)) _
  have src6 : HasWord u6 11 (a.b.request) := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd6 : canRead a.b (a.b.request+8) 8 := by
    have ok := g.requestRead (d := 8) (by decide)
    have al := g.requestAligned (d := 8) (by decide) (by decide)
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit6 : (a.b.request+8).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have req6 : reg u6 .x11 = a.b.request := by
    change u6.regs.get? .x11 = some a.b.request at src6
    simp [reg,src6]
  have val6 : mappedBytes (mapping a u6) (a.b.request+8) 8 = BitVec.ofNat 64 a.b.connOffset :=
    (mappedWord fit6 rfl).trans (bank.conn g e.fields (mappedWord fit6 rfl))
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 11) (dst := 9) (by decide +kernel)
    (inst46 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src6 8 rfl (a.b.request+8) rfl rd6 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val6] at mv6 p7
  let u7 := regStep l.actualEntry 46 u6 9 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u7 48 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 46,
    fetchWidth (address l.actualEntry 46) 46,[(.read,reg u6 .x11+8,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,req6] at r6
  have h7 : HasWord u7 9 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have src7 : HasWord u7 9 (BitVec.ofNat 64 a.b.connOffset) := by
    exact h7
  have arg7 : HasWord u7 25 (a.b.arena) := by
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv7,p8⟩ := one_add e p7 (lhs := 9) (rhs := 25) (dst := 9) (by decide +kernel)
    (inst48 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src7 arg7 rfl
  rw [show (BitVec.ofNat 64 a.b.connOffset) + (a.b.arena) = a.b.connection
    from BitVec.add_comm _ _] at mv7 p8
  let u8 := regStep l.actualEntry 48 u7 9 (a.b.connection)
  change At (a := a) l u8 50 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 48,
    fetchWidth (address l.actualEntry 48) 48,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 9 (a.b.connection) := word_set (validReg _ (by decide)) _
  have src8 : HasWord u8 11 (a.b.request) := by
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd8 : canRead a.b (a.b.request+32) 8 := by
    have ok := g.requestRead (d := 32) (by decide)
    have al := g.requestAligned (d := 32) (by decide) (by decide)
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit8 : (a.b.request+32).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 32) (by decide))
  have req8 : reg u8 .x11 = a.b.request := by
    change u8.regs.get? .x11 = some a.b.request at src8
    simp [reg,src8]
  have val8 : mappedBytes (mapping a u8) (a.b.request+32) 8 = BitVec.ofNat 64 a.b.q.skip :=
    (mappedWord fit8 rfl).trans (bank.skip g e.fields (mappedWord fit8 rfl))
  obtain ⟨mv8,p9⟩ := one_load8 e p8 (src := 11) (dst := 19) (by decide +kernel)
    (inst50 u8 (e.controls _ p8.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src8 32 rfl (a.b.request+32) rfl rd8 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val8] at mv8 p9
  let u9 := regStep l.actualEntry 50 u8 19 (BitVec.ofNat 64 a.b.q.skip)
  change At (a := a) l u9 54 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[(.read,reg u8 .x11+32,8)]⟩] u8 u9 at r8
  rw [← e.located.entry,req8] at r8
  have h9 : HasWord u9 19 (BitVec.ofNat 64 a.b.q.skip) := word_set (validReg _ (by decide)) _
  have src9 : HasWord u9 19 (BitVec.ofNat 64 a.b.q.skip) := by
    exact h9
  have arg9 : HasWord u9 13 (a.b.output) := by
    iterate 9 (apply HasWord.regKeep _ (by decide))
    exact output
  obtain ⟨mv9,p10⟩ := one_add e p9 (lhs := 19) (rhs := 13) (dst := 19) (by decide +kernel)
    (inst54 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src9 arg9 rfl
  rw [show (BitVec.ofNat 64 a.b.q.skip) + (a.b.output) = a.b.cursor
    from BitVec.add_comm _ _] at mv9 p10
  let u10 := regStep l.actualEntry 54 u9 19 (a.b.cursor)
  change At (a := a) l u10 56 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[]⟩] u9 u10 at r9
  rw [← e.located.entry] at r9
  have h10 : HasWord u10 19 (a.b.cursor) := word_set (validReg _ (by decide)) _
  have arg10 : HasWord u10 19 (a.b.cursor) := by
    exact h10
  obtain ⟨mv10,p11⟩ := one_add e p10 (lhs := 0) (rhs := 19) (dst := 27) (by decide +kernel)
    (inst56 u10 (e.controls _ p10.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg10 rfl
  rw [show (0 : Address) + (a.b.cursor) = a.b.cursor
    by simp] at mv10 p11
  let u11 := regStep l.actualEntry 56 u10 27 (a.b.cursor)
  change At (a := a) l u11 58 at p11
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 56,
    fetchWidth (address l.actualEntry 56) 56,[]⟩] u10 u11 at r10
  rw [← e.located.entry] at r10
  have h11 : HasWord u11 27 (a.b.cursor) := word_set (validReg _ (by decide)) _
  have src11 : HasWord u11 11 (a.b.request) := by
    iterate 11 (apply HasWord.regKeep _ (by decide))
    exact request
  have rd11 : canRead a.b (a.b.request+24) 8 := by
    have ok := g.requestRead (d := 24) (by decide)
    have al := g.requestAligned (d := 24) (by decide) (by decide)
    exact ⟨by decide,al,.inr (.inl ok)⟩
  have fit11 : (a.b.request+24).toNat+8 ≤ 2^64 :=
    subvalid g.args (by simpa using g.requestRead (d := 24) (by decide))
  have req11 : reg u11 .x11 = a.b.request := by
    change u11.regs.get? .x11 = some a.b.request at src11
    simp [reg,src11]
  have val11 : mappedBytes (mapping a u11) (a.b.request+24) 8 = BitVec.ofNat 64 a.b.q.room :=
    (mappedWord fit11 rfl).trans (bank.room g e.fields (mappedWord fit11 rfl))
  obtain ⟨mv11,p12⟩ := one_load8 e p11 (src := 11) (dst := 20) (by decide +kernel)
    (inst58 u11 (e.controls _ p11.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src11 24 rfl (a.b.request+24) rfl rd11 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val11] at mv11 p12
  let u12 := regStep l.actualEntry 58 u11 20 (BitVec.ofNat 64 a.b.q.room)
  change At (a := a) l u12 62 at p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[(.read,reg u11 .x11+24,8)]⟩] u11 u12 at r11
  rw [← e.located.entry,req11] at r11
  have h12 : HasWord u12 20 (BitVec.ofNat 64 a.b.q.room) := word_set (validReg _ (by decide)) _
  have src12 : HasWord u12 20 (BitVec.ofNat 64 a.b.q.room) := by
    exact h12
  have arg12 : HasWord u12 19 (a.b.cursor) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h10
  obtain ⟨mv12,p13⟩ := one_add e p12 (lhs := 20) (rhs := 19) (dst := 20) (by decide +kernel)
    (inst62 u12 (e.controls _ p12.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src12 arg12 rfl
  rw [show (BitVec.ofNat 64 a.b.q.room) + (a.b.cursor) = a.b.cursor + BitVec.ofNat 64 a.b.q.room
    from BitVec.add_comm _ _] at mv12 p13
  let u13 := regStep l.actualEntry 62 u12 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room)
  change At (a := a) l u13 64 at p13
  have r12 := mv12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[]⟩] u12 u13 at r12
  rw [← e.located.entry] at r12
  have h13 : HasWord u13 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room) := word_set (validReg _ (by decide)) _
  have src13 : HasWord u13 18 (a.b.stream) := by
    iterate 7 (apply HasWord.regKeep _ (by decide))
    exact h6
  have arg13 : HasWord u13 25 (a.b.arena) := by
    iterate 12 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv13,p14⟩ := one_sub e p13 (lhs := 18) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst64 u13 (e.controls _ p13.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src13 arg13 rfl
  rw [show (a.b.stream) - (a.b.arena) = BitVec.ofNat 64 a.b.streamOffset
    by rw [Buffers.stream,BitVec.add_comm,BitVec.add_sub_cancel]] at mv13 p14
  let u14 := regStep l.actualEntry 64 u13 5 (BitVec.ofNat 64 a.b.streamOffset)
  change At (a := a) l u14 68 at p14
  have r13 := mv13.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 64,
    fetchWidth (address l.actualEntry 64) 64,[]⟩] u13 u14 at r13
  rw [← e.located.entry] at r13
  have h14 : HasWord u14 5 (BitVec.ofNat 64 a.b.streamOffset) := word_set (validReg _ (by decide)) _
  have src14 : HasWord u14 2 (a.b.fp .linuxRV) := by
    iterate 14 (apply HasWord.regKeep _ (by decide))
    exact sp
  have arg14 : HasWord u14 5 (BitVec.ofNat 64 a.b.streamOffset) := by
    exact h14
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv14,p15⟩ := one_store8 e p14 (base := 2) (src := 5) (by decide +kernel)
    (inst68 u14 (e.controls _ p14.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) src14 arg14 112 rfl rfl slot.1 slot.1.2.1
  let u15 := storeStep l.actualEntry 68 u14 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 a.b.streamOffset).setWidth (8*8))
  change At (a := a) l u15 70 at p15
  have r14 := mv14.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,
    fetchWidth (address l.actualEntry 68) 68,[(.write,reg u14 .x2+112,8)]⟩] u14 u15 at r14
  rw [← e.located.entry,reg2 src14] at r14
  have mem := slot_store (off := 68) (w := BitVec.ofNat 64 a.b.streamOffset) (s := u14) e slot
  have bank1 := bank.push (i := 112) (w := BitVec.ofNat 64 a.b.streamOffset) g (by decide) (by decide)
    (by simp [saved]) mem
  have src15 : HasWord u15 25 (a.b.arena) := by
    apply HasWord.storeKeep
    iterate 13 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv15,p16⟩ := one_addi e p15 (src := 25) (dst := 10) (by decide +kernel)
    (inst70 u15 (e.controls _ p15.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src15 928 rfl
  let u16 := regStep l.actualEntry 70 u15 10 (tablePtr a.b)
  change At (a := a) l u16 74 at p16
  have r15 := mv15.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,
    fetchWidth (address l.actualEntry 70) 70,[]⟩] u15 u16 at r15
  rw [← e.located.entry] at r15
  have h16 : HasWord u16 10 (tablePtr a.b) := word_set (validReg _ (by decide)) _
  have src16 : HasWord u16 2 (a.b.fp .linuxRV) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 14 (apply HasWord.regKeep _ (by decide))
    exact sp
  obtain ⟨mv16,p17⟩ := one_addi e p16 (src := 2) (dst := 11) (by decide +kernel)
    (inst74 u16 (e.controls _ p16.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src16 112 rfl
  let u17 := regStep l.actualEntry 74 u16 11 (indexInput .linuxRV a.b)
  change At (a := a) l u17 76 at p17
  have r16 := mv16.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 74,
    fetchWidth (address l.actualEntry 74) 74,[]⟩] u16 u17 at r16
  rw [← e.located.entry] at r16
  have h17 : HasWord u17 11 (indexInput .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have src17 : HasWord u17 2 (a.b.fp .linuxRV) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 14 (apply HasWord.regKeep _ (by decide))
    exact sp
  obtain ⟨mv17,p18⟩ := one_addi e p17 (src := 2) (dst := 12) (by decide +kernel)
    (inst76 u17 (e.controls _ p17.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src17 120 rfl
  let u18 := regStep l.actualEntry 76 u17 12 (indexOutput .linuxRV a.b)
  change At (a := a) l u18 78 at p18
  have r17 := mv17.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 76,
    fetchWidth (address l.actualEntry 76) 76,[]⟩] u17 u18 at r17
  rw [← e.located.entry] at r17
  have h18 : HasWord u18 12 (indexOutput .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have tail : Path engine .linuxRV a.b (indexSetupLog a.b) u0 u18 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17)))))))))))))))))
  refine ⟨u18,?_,p18,bank1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold indexPrefix
    rw [List.map_append]
    exact .append beg (.block tail (indexSetupScope e))
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 14 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 13 (apply HasWord.regKeep _ (by decide))
    exact h1
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 12 (apply HasWord.regKeep _ (by decide))
    exact h2
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 8 (apply HasWord.regKeep _ (by decide))
    exact h6
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 6 (apply HasWord.regKeep _ (by decide))
    exact h8
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h10
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h13
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 11 (apply HasWord.regKeep _ (by decide))
    exact h3
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 10 (apply HasWord.regKeep _ (by decide))
    exact h4
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h11
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h16
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h17
  · exact h18

end Quic.StreamOut.RISCV64
