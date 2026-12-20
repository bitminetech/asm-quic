import Proofs.QuicTPReadRISCV64TokenFlag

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


def txLoadLog (b : Buffers) : List Event :=
  [⟨address b.entry 1020,fetchWidth (address b.entry 1020) 1020,[]⟩,
   ⟨address b.entry 1024,fetchWidth (address b.entry 1024) 1024,[(.read,fieldAddr b 2056,8)]⟩,
   ⟨address b.entry 1028,fetchWidth (address b.entry 1028) 1028,[]⟩,
   ⟨address b.entry 1032,fetchWidth (address b.entry 1032) 1032,[(.read,fieldAddr b 2112,8)]⟩]

theorem txLoadScope (e : Loaded l a) : Scoped .linuxRV a.b (txLoadLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1020)
    (by change 1020 + _ ≤ 1088;have := (fw 1020).2;omega) (fw 1020).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1024)
    (by change 1024 + _ ≤ 1088;have := (fw 1024).2;omega) (fw 1024).1 (singleAccess
      (x := (.read,fieldAddr a.b 2056,8))
      (show reads .linuxRV a.b (fieldAddr a.b 2056) 8 from
        .inl (g.connectionRead (d := 2056) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1028)
    (by change 1028 + _ ≤ 1088;have := (fw 1028).2;omega) (fw 1028).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1032)
    (by change 1032 + _ ≤ 1088;have := (fw 1032).2;omega) (fw 1032).1 (singleAccess
      (x := (.read,fieldAddr a.b 2112,8))
      (show reads .linuxRV a.b (fieldAddr a.b 2112) 8 from
        .inl (g.connectionRead (d := 2112) (by decide))))) ?_
  exact .empty


theorem reg31val {v : Address} (h : HasWord s 31 v) : reg s .x31 = v := by
  change s.regs.get? .x31 = some v at h
  simp [reg,h]

theorem txLoad (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1020)
    (mem : BeforeTx a.b (bytes a a.initial) (bytes a s) q) :
    ∃ t, Route engine .linuxRV a.b c ((txLoadLog a.b).map Observation.step) s t ∧
      CommitAt l a t 1036 ∧ bytes a t = bytes a s ∧
      HasWord t 5 (BitVec.ofNat 64 q.limits.maxData) ∧
      HasWord t 6 (BitVec.ofNat 64 (priorMax a.b (bytes a a.initial))) := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 9) (dst := 31) (by decide +kernel)
    (outputOpDecode29 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.conn 2047 rfl
  let u1 := regStep l.actualEntry 1020 s 31 (a.b.connection+2047)
  change At (a := a) l u1 1024 at p1
  have base1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have ok1 : canRead a.b (fieldAddr a.b 2056) 8 :=
    ⟨by decide,g.connectionAligned (d := 2056) (by decide) (by decide),.inl (g.connectionRead (d := 2056) (by decide))⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 31) (dst := 5) (by decide +kernel)
    (outputOpDecode30 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ base1 9 rfl (fieldAddr a.b 2056) (by unfold fieldAddr;rw [BitVec.add_assoc];rfl) ok1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have m1 : mappedBytes (mapping a u1) (fieldAddr a.b 2056) 8 = wordAt (bytes a s) (fieldAddr a.b 2056) :=
    mappedWord (g.connectionFit (d := 2056) (by decide)) (show bytes a u1 = bytes a s from bytes_mem_congr rfl)
  rw [m1] at r1 p2
  let u2 := regStep l.actualEntry 1024 u1 5 (wordAt (bytes a s) (fieldAddr a.b 2056))
  have val1 : HasWord u2 5 (wordAt (bytes a s) (fieldAddr a.b 2056)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 1028 at p2
  have conn2 : HasWord u2 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := (h.sp.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 9) (dst := 31) (by decide +kernel)
    (outputOpDecode31 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ conn2 2047 rfl
  let u3 := regStep l.actualEntry 1028 u2 31 (a.b.connection+2047)
  change At (a := a) l u3 1032 at p3
  have base3 : HasWord u3 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have ok3 : canRead a.b (fieldAddr a.b 2112) 8 :=
    ⟨by decide,g.connectionAligned (d := 2112) (by decide) (by decide),.inl (g.connectionRead (d := 2112) (by decide))⟩
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 31) (dst := 6) (by decide +kernel)
    (outputOpDecode32 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ base3 65 rfl (fieldAddr a.b 2112) (by unfold fieldAddr;rw [BitVec.add_assoc];rfl) ok3
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have m3 : mappedBytes (mapping a u3) (fieldAddr a.b 2112) 8 = wordAt (bytes a s) (fieldAddr a.b 2112) :=
    mappedWord (g.connectionFit (d := 2112) (by decide)) (show bytes a u3 = bytes a s from bytes_mem_congr rfl)
  rw [m3] at r3 p4
  let u4 := regStep l.actualEntry 1032 u3 6 (wordAt (bytes a s) (fieldAddr a.b 2112))
  have val3 : HasWord u4 6 (wordAt (bytes a s) (fieldAddr a.b 2112)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u4 1036 at p4
  have path : Path engine .linuxRV a.b (txLoadLog a.b) s u4 := by
    have log : [observe (address l.actualEntry 1020) 1020 s,observe (address l.actualEntry 1024) 1024 u1,
        observe (address l.actualEntry 1028) 1028 u2,observe (address l.actualEntry 1032) 1032 u3] =
        txLoadLog a.b := by
      rw [← e.located.entry]
      simp [txLoadLog,observe,reg31val base1,reg31val base3,fieldAddr,BitVec.add_assoc]
    rw [← log];exact ((r0.path.append r1.path).append r2.path).append r3.path
  obtain ⟨peer,old⟩ := mem.operands g
  rw [peer] at val1
  rw [old] at val3
  exact ⟨u4,.block path (txLoadScope e),⟨p4,(sp2.regKeep (by decide)).regKeep (by decide),
    (conn2.regKeep (by decide)).regKeep (by decide),h.outside,h.bank⟩,bytes_mem_congr rfl,
    (val1.regKeep (by decide)).regKeep (by decide),val3⟩

end Quic.TPRead.RISCV64
