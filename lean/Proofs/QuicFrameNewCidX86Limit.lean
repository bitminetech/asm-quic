import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Measure

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)
open Quic.Vget.X86_64 (allOnes)

theorem isZero (x : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q (x) u f) = decide (x = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]


def testZeroLog (p : Buffers) : List Event :=
  [⟨p.entry + 181, 3, []⟩,
   ⟨p.entry + 184, 6, []⟩]

theorem testZero (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p50 : At a s 181) :
    ∃ t, Runs a (testZeroLog a.b) s t ∧ Measured a seq prior i n t ∧
      At a t (if n = 0 then 683 else 190) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by rw [← BitVec.toNat_inj,size]; rfl
  let u51 := op4885c9 s
  have r50 := site50 e p50
  have p51 : At a u51 184 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change s.rip + 3 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u51.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.rcx _ s.flags) = _
    rw [isZero,q.len]; exact decide_eq_decide.mpr zero
  have r51 := site51 e p51
  have run := r50.append (r51)
  let t := {u51 with rip := (buffers a).entry + BitVec.ofNat 64 (if n = 0 then 683 else 190)}
  have eq : op0f84ed010000 u51 = t := by
    unfold op0f84ed010000 t
    rw [bit,p51.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 184 + 6+493 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : n = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testZeroLog,List.cons_append,List.nil_append,p50.pc,p51.pc] using run

def testLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 190, 7, []⟩,
   ⟨p.entry + 197, 3, []⟩,
   ⟨p.entry + 200, 6, []⟩]

theorem testLimit (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p52 : At a s 190) :
    ∃ t, Runs a (testLimitLog a.b) s t ∧ Measured a seq prior i n t ∧
      At a t (if 20 < n then 683 else 206) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let u53 := op48c7c014000000 s
  have r52 := site52 e p52
  have p53 : At a u53 197 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change s.rip + 7 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have lim : u53.regs.rax = 20#64 := rfl
  have lengthReg : u53.regs.rcx = BitVec.ofNat 64 n := q.len
  have top : (20#64).toNat = 20 := rfl
  let u54 := op4839c8 u53
  have r53 := site53 e p53
  have p54 : At a u54 200 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.rip + 3 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u54.flags = decide (20 < n) := by
    change (Flags.sub .q u53.regs.rax u53.regs.rcx u53.flags).cf = _
    rw [carry,lim,lengthReg,top,size]
  have r54 := site54 e p54
  have run := r52.append (r53.append (r54))
  let t := {u54 with rip := (buffers a).entry + BitVec.ofNat 64 (if 20 < n then 683 else 206)}
  have eq : op0f82dd010000 u54 = t := by
    unfold op0f82dd010000 t
    rw [bit,p54.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 200 + 6+477 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : 20 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testLimitLog,List.cons_append,List.nil_append,p52.pc,p53.pc,p54.pc] using run

end Quic.FrameNewCid.X86_64
