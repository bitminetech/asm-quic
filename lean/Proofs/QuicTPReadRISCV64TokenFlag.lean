import Proofs.QuicTPReadRISCV64PublishToken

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


def flagLog (b : Buffers) : List Event :=
  [⟨address b.entry 1006,fetchWidth (address b.entry 1006) 1006,[(.read,fieldAddr b 72,8)]⟩,
   ⟨address b.entry 1010,fetchWidth (address b.entry 1010) 1010,[]⟩,
   ⟨address b.entry 1012,fetchWidth (address b.entry 1012) 1012,[]⟩,
   ⟨address b.entry 1016,fetchWidth (address b.entry 1016) 1016,[(.write,fieldAddr b 72,8)]⟩]

theorem flagScope (e : Loaded l a) : Scoped .linuxRV a.b (flagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1006)
    (by change 1006 + _ ≤ 1088;have := (fw 1006).2;omega) (fw 1006).1 (singleAccess
      (x := (.read,fieldAddr a.b 72,8))
      (show reads .linuxRV a.b (fieldAddr a.b 72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1010)
    (by change 1010 + _ ≤ 1088;have := (fw 1010).2;omega) (fw 1010).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1012)
    (by change 1012 + _ ≤ 1088;have := (fw 1012).2;omega) (fw 1012).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1016)
    (by change 1016 + _ ≤ 1088;have := (fw 1016).2;omega) (fw 1016).1 (singleAccess
      (x := (.write,fieldAddr a.b 72,8))
      (show writes .linuxRV a.b (fieldAddr a.b 72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  exact .empty


theorem setFlag (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1006)
    (mem : BeforeFlag a.b (bytes a a.initial) (bytes a s) q) (ok : q.token = some v) :
    ∃ t, Route engine .linuxRV a.b c ((flagLog a.b).map Observation.step) s t ∧
      CommitAt l a t 1020 ∧ BeforeTx a.b (bytes a a.initial) (bytes a t) q := by
  have g := e.geometry
  have ok0 : canRead a.b (fieldAddr a.b 72) 8 :=
    ⟨by decide,g.connectionAligned (d := 72) (by decide) (by decide),.inl (g.connectionRead (d := 72) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (outputOpDecode25 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.conn 72 rfl (fieldAddr a.b 72) rfl ok0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have m0 : mappedBytes (mapping a s) (fieldAddr a.b 72) 8 = wordAt (bytes a s) (fieldAddr a.b 72) :=
    mappedWord (g.connectionFit (d := 72) (by decide)) (show bytes a s = bytes a s from bytes_mem_congr rfl)
  rw [m0] at r0 p1
  let u1 := regStep l.actualEntry 1006 s 5 (wordAt (bytes a s) (fieldAddr a.b 72))
  have val0 : HasWord u1 5 (wordAt (bytes a s) (fieldAddr a.b 72)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 1010 at p1
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 31) (by decide +kernel)
    (outputOpDecode26 u1 (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 65536
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u2 := regStep l.actualEntry 1010 u1 31 65536
  change At (a := a) l u2 1012 at p2
  have v31 : HasWord u2 31 65536 := word_set (validReg _ (by decide)) _
  have v5 : HasWord u2 5 (wordAt (bytes a s) (fieldAddr a.b 72)) := val0.regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_or e p2 (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (outputOpDecode27 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v5 v31 rfl
  let u3 := regStep l.actualEntry 1012 u2 5 (wordAt (bytes a s) (fieldAddr a.b 72) ||| 65536)
  change At (a := a) l u3 1016 at p3
  have val : HasWord u3 5 (wordAt (bytes a s) (fieldAddr a.b 72) ||| 65536) := word_set (validReg _ (by decide)) _
  have conn3 : HasWord u3 9 a.b.connection :=
    ((h.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) :=
    ((h.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have ok3 : canWrite a.b (fieldAddr a.b 72) 8 :=
    ⟨by decide,g.connectionAligned (d := 72) (by decide) (by decide),.inl (g.connectionRead (d := 72) (by decide))⟩
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 9) (src := 5) (by decide +kernel)
    (outputOpDecode28 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) _ _ (fieldAddr a.b 72) conn3 val 72 rfl rfl ok3 ok3.2.1
  let u4 := storeStep l.actualEntry 1016 u3 (a.physical (fieldAddr a.b 72)) 8
    ((wordAt (bytes a s) (fieldAddr a.b 72) ||| 65536).setWidth (8*8))
  have store3 : bytes a u4 = written (bytes a u3) (fieldAddr a.b 72) (wordAt (bytes a s) (fieldAddr a.b 72) ||| 65536) :=
    slot_store e ⟨ok3,g.connectionFit (d := 72) (by decide)⟩
  change At (a := a) l u4 1020 at p4
  have path : Path engine .linuxRV a.b (flagLog a.b) s u4 := by
    have log : [observe (address l.actualEntry 1006) 1006 s,observe (address l.actualEntry 1010) 1010 u1,
        observe (address l.actualEntry 1012) 1012 u2,observe (address l.actualEntry 1016) 1016 u3] =
        flagLog a.b := by
      rw [← e.located.entry]
      simp [flagLog,observe,connReg h.conn,connReg conn3,fieldAddr]
    rw [← log];exact ((r0.path.append r1.path).append r2.path).append r3.path
  rw [show bytes a u3 = bytes a s from bytes_mem_congr rfl] at store3
  have keep := (written_record g (d := 72) (by decide) store3).1
  exact ⟨u4,.block path (flagScope e),⟨p4,sp3.storeKeep,conn3.storeKeep,
    h.outside.store g (d := 72) (by decide) store3,h.bankKeep e keep⟩,mem.finish g ok store3⟩

def publishTokenLog (b : Buffers) (present : Bool) :=
  tokenBitLog b ++ (if present then sendTokenLog b ++ flagLog b else [])

theorem publishToken (e : Loaded l a) (c : Children RAMMachine) (h : PublishAt l a s 986 m q 9) :
    ∃ t, Route engine .linuxRV a.b c
      ((publishTokenLog a.b q.token.isSome).map Observation.step) s t ∧
      CommitAt l a t 1020 ∧ BeforeTx a.b (bytes a a.initial) (bytes a t) q := by
  obtain ⟨u,r0,h0,mem0⟩ := tokenBit e c h
  cases ok : q.token with
  | none =>
    rw [ok] at h0
    refine ⟨u,?_,h0,mem0.noToken ok⟩
    simpa [publishTokenLog] using r0
  | some v =>
    rw [ok] at h0
    obtain ⟨w,r1,h1,before⟩ := sendToken e c h0 mem0 ok
    obtain ⟨t,r2,h2,done⟩ := setFlag e c h1 before ok
    refine ⟨t,?_,h2,done⟩
    simp only [publishTokenLog,Option.isSome_some,if_true,List.map_append]
    exact r0.append (r1.append r2)

end Quic.TPRead.RISCV64
