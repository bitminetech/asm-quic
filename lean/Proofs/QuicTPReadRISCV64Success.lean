import Proofs.QuicTPReadRISCV64TxSelect

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def txStoreLog (b : Buffers) : List Event :=
  [⟨address b.entry 1042,fetchWidth (address b.entry 1042) 1042,[]⟩,
   ⟨address b.entry 1046,fetchWidth (address b.entry 1046) 1046,[(.write,fieldAddr b 2112,8)]⟩]

theorem txStoreScope (e : Loaded l a) : Scoped .linuxRV a.b (txStoreLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1042)
    (by change 1042 + _ ≤ 1088;have := (fw 1042).2;omega) (fw 1042).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1046)
    (by change 1046 + _ ≤ 1088;have := (fw 1046).2;omega) (fw 1046).1 (singleAccess
      (x := (.write,fieldAddr a.b 2112,8))
      (show writes .linuxRV a.b (fieldAddr a.b 2112) 8 from
        .inl (g.connectionRead (d := 2112) (by decide))))) ?_
  exact .empty


theorem txStore (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1042)
    (mem : BeforeTx a.b (bytes a a.initial) (bytes a s) q)
    (val : HasWord s 6 (BitVec.ofNat 64 (max (priorMax a.b (bytes a a.initial)) q.limits.maxData))) :
    ∃ t, Route engine .linuxRV a.b c ((txStoreLog a.b).map Observation.step) s t ∧
      CommitAt l a t 1050 ∧ Published a.b (bytes a a.initial) (bytes a t) q := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 9) (dst := 31) (by decide +kernel)
    (outputOpDecode35 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.conn 2047 rfl
  let u1 := regStep l.actualEntry 1042 s 31 (a.b.connection+2047)
  change At (a := a) l u1 1046 at p1
  have base1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have result : HasWord u1 6 (BitVec.ofNat 64 (max (priorMax a.b (bytes a a.initial)) q.limits.maxData)) :=
    val.regKeep (by decide)
  have ok1 : canWrite a.b (fieldAddr a.b 2112) 8 :=
    ⟨by decide,g.connectionAligned (d := 2112) (by decide) (by decide),.inl (g.connectionRead (d := 2112) (by decide))⟩
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 31) (src := 6) (by decide +kernel)
    (outputOpDecode36 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) _ _ (fieldAddr a.b 2112) base1 result 65 rfl (by unfold fieldAddr;rw [BitVec.add_assoc];rfl) ok1 ok1.2.1
  let u2 := storeStep l.actualEntry 1046 u1 (a.physical (fieldAddr a.b 2112)) 8
    ((BitVec.ofNat 64 (max (priorMax a.b (bytes a a.initial)) q.limits.maxData)).setWidth (8*8))
  have store1 : bytes a u2 = written (bytes a u1) (fieldAddr a.b 2112) (BitVec.ofNat 64 (max (priorMax a.b (bytes a a.initial)) q.limits.maxData)) :=
    slot_store e ⟨ok1,g.connectionFit (d := 2112) (by decide)⟩
  change At (a := a) l u2 1050 at p2
  have path : Path engine .linuxRV a.b (txStoreLog a.b) s u2 := by
    have log : [observe (address l.actualEntry 1042) 1042 s,observe (address l.actualEntry 1046) 1046 u1] =
        txStoreLog a.b := by
      rw [← e.located.entry]
      simp [txStoreLog,observe,reg31val base1,fieldAddr,BitVec.add_assoc]
    rw [← log];exact r0.path.append r1.path
  rw [show bytes a u1 = bytes a s from bytes_mem_congr rfl] at store1
  have keep := (written_record g (d := 2112) (by decide) store1).1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have conn1 : HasWord u1 9 a.b.connection := h.conn.regKeep (by decide)
  exact ⟨u2,.block path (txStoreScope e),⟨p2,sp1.storeKeep,conn1.storeKeep,
    h.outside.store g (d := 2112) (by decide) store1,h.bankKeep e keep⟩,mem.store g store1⟩

def txLog (b : Buffers) (full : Bool) :=
  txLoadLog b ++ chooseLimitLog b full ++ txStoreLog b

theorem transmit (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1020)
    (mem : BeforeTx a.b (bytes a a.initial) (bytes a s) q) :
    ∃ t, Route engine .linuxRV a.b c
      ((txLog a.b (decide (q.limits.maxData ≤ priorMax a.b (bytes a a.initial)))).map Observation.step) s t ∧
      CommitAt l a t 1050 ∧ Published a.b (bytes a a.initial) (bytes a t) q := by
  obtain ⟨u,r0,h0,m0,peer,old⟩ := txLoad e c h mem
  obtain ⟨w,r1,h1,m1,val⟩ := chooseLimit e c h0 mem.staged.words.2.2.1 (tx_bound _) peer old
  have same : BeforeTx a.b (bytes a a.initial) (bytes a w) q := by rw [m1,m0];exact mem
  obtain ⟨t,r2,h2,done⟩ := txStore e c h1 same val
  refine ⟨t,?_,h2,done⟩
  simp only [txLog,List.map_append]
  exact (r0.append r1).append r2

def successLog (b : Buffers) : List Event :=
  [⟨address b.entry 1050,fetchWidth (address b.entry 1050) 1050,[]⟩,
   ⟨address b.entry 1052,fetchWidth (address b.entry 1052) 1052,[]⟩]

theorem successScope (e : Loaded l a) : Scoped .linuxRV a.b (successLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1050)
    (by change 1050 + _ ≤ 1088;have := (fw 1050).2;omega) (fw 1050).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1052)
    (by change 1052 + _ ≤ 1088;have := (fw 1052).2;omega) (fw 1052).1 noAccess) ?_
  exact .empty


def finishLog (b : Buffers) := successLog b ++ restoreLog b

theorem success (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1050) :
    ∃ t, Route engine .linuxRV a.b c ((finishLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (outputOpDecode37 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1050 s 10 0
  change At (a := a) l u 1052 at p1
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have val : HasWord u 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 1056) (by decide +kernel)
    (outputOpDecode38 u (e.controls _ p1.frame).2.1) 4 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let w := jumpStep l.actualEntry 1052 u (address l.actualEntry 1056)
  have path : Path engine .linuxRV a.b (successLog a.b) s w := by
    rw [successLog,e.located.entry]
    exact r0.path.append r1.path
  have ready : Ready l a w := ⟨p2,sp.jump,h.bank⟩
  obtain ⟨t,back,abi,zero,kept⟩ := epilogue e ready c val.jump
  refine ⟨t,?_,abi,zero,kept⟩
  rw [finishLog,List.map_append];exact (Route.block path (successScope e)).append back

end Quic.TPRead.RISCV64
