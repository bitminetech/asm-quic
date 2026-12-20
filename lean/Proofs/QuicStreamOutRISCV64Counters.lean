import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Reload

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def chargeStreamLog (b : Buffers) : List Event :=
  [⟨address b.entry 952,fetchWidth (address b.entry 952) 952,[(.read,b.stream+104,8)]⟩,
   ⟨address b.entry 956,fetchWidth (address b.entry 956) 956,[]⟩,
   ⟨address b.entry 958,fetchWidth (address b.entry 958) 958,[(.write,b.stream+104,8)]⟩]

theorem chargeStreamScope (e : Loaded l a) : Scoped .linuxRV a.b (chargeStreamLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+104) 8 := .inl (g.streamRead (i := 104) (by decide))
  have wr := sentWrite .linuxRV a.b
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 952)
    (by change 952 + _ ≤ 1040;have := (fw 952).2;omega) (fw 952).1 (singleAccess
      (x := (.read,a.b.stream+104,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 956)
    (by change 956 + _ ≤ 1040;have := (fw 956).2;omega) (fw 956).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 958)
    (by change 958 + _ ≤ 1040;have := (fw 958).2;omega) (fw 958).1 (singleAccess
      (x := (.write,a.b.stream+104,8)) wr)) ?_
  exact .empty

theorem chargeStream (e : Loaded l a) (src : Billing l a s 952 q job n)
    (fit : q.sent+n < 2^64) :
    ∃ t, Path engine .linuxRV a.b (chargeStreamLog a.b) s t ∧
      Billing l a t 962 (addStream q n) job n := by
  have g := e.geometry
  have wr := sentWrite .linuxRV a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).sent
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  have grant : canWrite a.b (a.b.stream+104) 8 := ⟨by decide,g.streamAligned (i := 104) (by decide) (by decide),wr⟩
  have p0 := h.atSite
  let value := mappedBytes (mapping a s) (a.b.stream+104) 8
  let total := value + BitVec.ofNat 64 n
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 6) (by decide +kernel)
    (inst952 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 104 rfl (a.b.stream+104) rfl
    ⟨by decide,g.streamAligned (i := 104) (by decide) (by decide),.inl (g.streamRead (i := 104) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u1 := regStep l.actualEntry 952 s 6 value
  change At (a := a) l u1 956 at p1
  have h1 := h.regNext p1 (by decide)
  have arg1 : HasWord u1 6 value := word_set (validReg _ (by decide)) _
  have ev0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 952,fetchWidth (address l.actualEntry 952) 952,
    [(.read,reg s .x18+104,8)]⟩] s u1 at ev0
  have loc0 : reg s .x18+104 = a.b.stream+104 := by
    have get : s.regs.get? .x18 = some (a.b.stream) := h.stream
    simp [reg,get]
  rw [loc0] at ev0
  have count : HasWord u1 10 (BitVec.ofNat 64 n) := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact src.actual
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 6) (rhs := 10) (dst := 6) (by decide +kernel)
    (inst956 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) value _ arg1 count rfl
  let u2 := regStep l.actualEntry 956 u1 6 total
  change At (a := a) l u2 958 at p2
  have h2 := h1.regNext p2 (by decide)
  have arg2 : HasWord u2 6 total := word_set (validReg _ (by decide)) _
  have payload : HasWord u2 6 total := arg2
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 18) (src := 6) (by decide +kernel)
    (inst958 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+104) h2.stream payload 104 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 958 u2 (a.physical (a.b.stream+104)) 8 (total.setWidth (8*8))
  change At (a := a) l t 962 at p3
  have same : bytes a t = Quic.StreamFree.Registered.written (bytes a s) (a.b.stream+104) total :=
    store_bytes e (s := stage l.actualEntry 958 u2) (g.writeValid wr) grant total
  have ev2 := r2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 958,fetchWidth (address l.actualEntry 958) 958,
    [(.write,reg u2 .x18+104,8)]⟩] u2 t at ev2
  have loc2 : reg u2 .x18+104 = a.b.stream+104 := by
    have get : u2.regs.get? .x18 = some (a.b.stream) := h2.stream
    simp [reg,get]
  rw [loc2] at ev2
  rw [chargeStreamLog,e.located.entry]
  refine ⟨t,ev0.append (r1.path.append ev2),h2.storeNext p3,
    ⟨_,bank.writeState g (g.streamRead (i := 104) (by decide)) same,data.addStream g sum⟩,?_,?_,?_⟩
  · apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact src.actual
  · apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact src.flag
  · apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact src.count

def chargeConnectionLog (b : Buffers) : List Event :=
  [⟨address b.entry 962,fetchWidth (address b.entry 962) 962,[]⟩,
   ⟨address b.entry 966,fetchWidth (address b.entry 966) 966,[(.read,b.connection+2120,8)]⟩,
   ⟨address b.entry 970,fetchWidth (address b.entry 970) 970,[]⟩,
   ⟨address b.entry 972,fetchWidth (address b.entry 972) 972,[]⟩,
   ⟨address b.entry 976,fetchWidth (address b.entry 976) 976,[(.write,b.connection+2120,8)]⟩]

theorem chargeConnectionScope (e : Loaded l a) : Scoped .linuxRV a.b (chargeConnectionLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.connection+2120) 8 := .inl (g.connectionRead (i := 2120) (by decide))
  have wr := chargeWrite .linuxRV a.b
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 962)
    (by change 962 + _ ≤ 1040;have := (fw 962).2;omega) (fw 962).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 966)
    (by change 966 + _ ≤ 1040;have := (fw 966).2;omega) (fw 966).1 (singleAccess
      (x := (.read,a.b.connection+2120,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 970)
    (by change 970 + _ ≤ 1040;have := (fw 970).2;omega) (fw 970).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 972)
    (by change 972 + _ ≤ 1040;have := (fw 972).2;omega) (fw 972).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 976)
    (by change 976 + _ ≤ 1040;have := (fw 976).2;omega) (fw 976).1 (singleAccess
      (x := (.write,a.b.connection+2120,8)) wr)) ?_
  exact .empty

theorem chargeConnection (e : Loaded l a) (src : Billing l a s 962 q job n)
    (fit : q.connSent+n < 2^64) :
    ∃ t, Path engine .linuxRV a.b (chargeConnectionLog a.b) s t ∧
      Billing l a t 980 (addConnection q n) job n := by
  have g := e.geometry
  have wr := chargeWrite .linuxRV a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).charged
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  have grant : canWrite a.b (a.b.connection+2120) 8 := ⟨by decide,g.connAligned (i := 2120) (by decide) (by decide),wr⟩
  have p0 := h.atSite
  let value := mappedBytes (mapping a s) (a.b.connection+2120) 8
  let total := value + BitVec.ofNat 64 n
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst962 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.connection 2047 rfl
  let u1 := regStep l.actualEntry 962 s 31 (a.b.connection+2047)
  change At (a := a) l u1 966 at p1
  have h1 := h.regNext p1 (by decide)
  have arg1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 31) (dst := 7) (by decide +kernel)
    (inst966 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ arg1 73 rfl (a.b.connection+2120) (by change a.b.connection+2047+73 = _;rw [BitVec.add_assoc];rfl)
    ⟨by decide,g.connAligned (i := 2120) (by decide) (by decide),.inl (g.connectionRead (i := 2120) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u2 := regStep l.actualEntry 966 u1 7 value
  change At (a := a) l u2 970 at p2
  have h2 := h1.regNext p2 (by decide)
  have arg2 : HasWord u2 7 value := word_set (validReg _ (by decide)) _
  have ev1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 966,fetchWidth (address l.actualEntry 966) 966,
    [(.read,reg u1 .x31+73,8)]⟩] u1 u2 at ev1
  have loc1 : reg u1 .x31+73 = a.b.connection+2120 := by
    have get : u1.regs.get? .x31 = some (a.b.connection+2047) := arg1
    simp [reg,get,BitVec.add_assoc]
  rw [loc1] at ev1
  have count : HasWord u2 10 (BitVec.ofNat 64 n) := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact src.actual
  obtain ⟨r2,p3⟩ := one_add e p2 (lhs := 7) (rhs := 10) (dst := 7) (by decide +kernel)
    (inst970 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) value _ arg2 count rfl
  let u3 := regStep l.actualEntry 970 u2 7 total
  change At (a := a) l u3 972 at p3
  have h3 := h2.regNext p3 (by decide)
  have arg3 : HasWord u3 7 total := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 9) (dst := 31) (by decide +kernel)
    (inst972 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.connection 2047 rfl
  let u4 := regStep l.actualEntry 972 u3 31 (a.b.connection+2047)
  change At (a := a) l u4 976 at p4
  have h4 := h3.regNext p4 (by decide)
  have arg4 : HasWord u4 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have payload : HasWord u4 7 total := arg3.regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 31) (src := 7) (by decide +kernel)
    (inst976 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+2120) arg4 payload 73 rfl (by change a.b.connection+2047+73 = _;rw [BitVec.add_assoc];rfl) grant grant.2.1
  let t := storeStep l.actualEntry 976 u4 (a.physical (a.b.connection+2120)) 8 (total.setWidth (8*8))
  change At (a := a) l t 980 at p5
  have same : bytes a t = Quic.StreamFree.Registered.written (bytes a s) (a.b.connection+2120) total :=
    store_bytes e (s := stage l.actualEntry 976 u4) (g.writeValid wr) grant total
  have ev4 := r4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 976,fetchWidth (address l.actualEntry 976) 976,
    [(.write,reg u4 .x31+73,8)]⟩] u4 t at ev4
  have loc4 : reg u4 .x31+73 = a.b.connection+2120 := by
    have get : u4.regs.get? .x31 = some (a.b.connection+2047) := arg4
    simp [reg,get,BitVec.add_assoc]
  rw [loc4] at ev4
  rw [chargeConnectionLog,e.located.entry]
  refine ⟨t,r0.path.append (ev1.append (r2.path.append (r3.path.append ev4))),h4.storeNext p5,
    ⟨_,bank.writeState g (g.connectionRead (i := 2120) (by decide)) same,data.addConnection g sum⟩,?_,?_,?_⟩
  · apply HasWord.storeKeep
    iterate 4 apply HasWord.regKeep _ (by decide)
    exact src.actual
  · apply HasWord.storeKeep
    iterate 4 apply HasWord.regKeep _ (by decide)
    exact src.flag
  · apply HasWord.storeKeep
    iterate 4 apply HasWord.regKeep _ (by decide)
    exact src.count

end Quic.StreamOut.RISCV64
