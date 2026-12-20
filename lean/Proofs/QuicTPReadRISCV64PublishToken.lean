import Proofs.QuicTPReadRISCV64Publication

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


def sendTokenLog (b : Buffers) : List Event :=
  [⟨address b.entry 994,fetchWidth (address b.entry 994) 994,[(.read,cell .linuxRV b 248,8)]⟩,
   ⟨address b.entry 996,fetchWidth (address b.entry 996) 996,[(.read,cell .linuxRV b 256,8)]⟩,
   ⟨address b.entry 998,fetchWidth (address b.entry 998) 998,[(.write,fieldAddr b 144,8)]⟩,
   ⟨address b.entry 1002,fetchWidth (address b.entry 1002) 1002,[(.write,fieldAddr b 152,8)]⟩]

theorem sendTokenScope (e : Loaded l a) : Scoped .linuxRV a.b (sendTokenLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 994)
    (by change 994 + _ ≤ 1088;have := (fw 994).2;omega) (fw 994).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 248,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 248) 8 from
        .inr (.inr (g.frameRead (d := 248) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 996)
    (by change 996 + _ ≤ 1088;have := (fw 996).2;omega) (fw 996).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 256,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 256) 8 from
        .inr (.inr (g.frameRead (d := 256) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 998)
    (by change 998 + _ ≤ 1088;have := (fw 998).2;omega) (fw 998).1 (singleAccess
      (x := (.write,fieldAddr a.b 144,8))
      (show writes .linuxRV a.b (fieldAddr a.b 144) 8 from
        .inl (g.connectionRead (d := 144) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1002)
    (by change 1002 + _ ≤ 1088;have := (fw 1002).2;omega) (fw 1002).1 (singleAccess
      (x := (.write,fieldAddr a.b 152,8))
      (show writes .linuxRV a.b (fieldAddr a.b 152) 8 from
        .inl (g.connectionRead (d := 152) (by decide))))) ?_
  exact .empty


theorem connReg {v : Address} (h : HasWord s 9 v) : reg s .x9 = v := by
  change s.regs.get? .x9 = some v at h
  simp [reg,h]

theorem sendToken (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 994)
    (mem : Publishing .linuxRV a.b (bytes a a.initial) m (bytes a s) q (saved a.initial) 9)
    (ok : q.token = some v) :
    ∃ t, Route engine .linuxRV a.b c ((sendTokenLog a.b).map Observation.step) s t ∧
      CommitAt l a t 1006 ∧ BeforeFlag a.b (bytes a a.initial) (bytes a t) q := by
  have g := e.geometry
  have ok0 : canRead a.b (cell .linuxRV a.b 248) 8 :=
    ⟨by decide,g.cellAligned (d := 248) (by decide) (by decide),.inr (.inr (g.frameRead (d := 248) (by decide) (by decide)))⟩
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 2) (dst := 5) (by decide +kernel)
    (outputOpDecode21 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 248 rfl (cell .linuxRV a.b 248) rfl ok0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have m0 : mappedBytes (mapping a s) (cell .linuxRV a.b 248) 8 = wordAt (bytes a s) (cell .linuxRV a.b 248) :=
    mappedWord (g.frameFit (d := 248) (by decide)) (show bytes a s = bytes a s from bytes_mem_congr rfl)
  rw [m0] at r0 p1
  let u1 := regStep l.actualEntry 994 s 5 (wordAt (bytes a s) (cell .linuxRV a.b 248))
  have val0 : HasWord u1 5 (wordAt (bytes a s) (cell .linuxRV a.b 248)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 996 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have ok1 : canRead a.b (cell .linuxRV a.b 256) 8 :=
    ⟨by decide,g.cellAligned (d := 256) (by decide) (by decide),.inr (.inr (g.frameRead (d := 256) (by decide) (by decide)))⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 6) (by decide +kernel)
    (outputOpDecode22 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ sp1 256 rfl (cell .linuxRV a.b 256) rfl ok1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have m1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 256) 8 = wordAt (bytes a s) (cell .linuxRV a.b 256) :=
    mappedWord (g.frameFit (d := 256) (by decide)) (show bytes a u1 = bytes a s from bytes_mem_congr rfl)
  rw [m1] at r1 p2
  let u2 := regStep l.actualEntry 996 u1 6 (wordAt (bytes a s) (cell .linuxRV a.b 256))
  have val1 : HasWord u2 6 (wordAt (bytes a s) (cell .linuxRV a.b 256)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 998 at p2
  have conn2 : HasWord u2 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have lo : HasWord u2 5 (wordAt (bytes a s) (cell .linuxRV a.b 248)) := val0.regKeep (by decide)
  have ok2 : canWrite a.b (fieldAddr a.b 144) 8 :=
    ⟨by decide,g.connectionAligned (d := 144) (by decide) (by decide),.inl (g.connectionRead (d := 144) (by decide))⟩
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
    (outputOpDecode23 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) _ _ (fieldAddr a.b 144) conn2 lo 144 rfl rfl ok2 ok2.2.1
  let u3 := storeStep l.actualEntry 998 u2 (a.physical (fieldAddr a.b 144)) 8
    ((wordAt (bytes a s) (cell .linuxRV a.b 248)).setWidth (8*8))
  have store2 : bytes a u3 = written (bytes a u2) (fieldAddr a.b 144) (wordAt (bytes a s) (cell .linuxRV a.b 248)) :=
    slot_store e ⟨ok2,g.connectionFit (d := 144) (by decide)⟩
  change At (a := a) l u3 1002 at p3
  have conn3 : HasWord u3 9 a.b.connection := conn2.storeKeep
  have high : HasWord u3 6 (wordAt (bytes a s) (cell .linuxRV a.b 256)) := val1.storeKeep
  have ok3 : canWrite a.b (fieldAddr a.b 152) 8 :=
    ⟨by decide,g.connectionAligned (d := 152) (by decide) (by decide),.inl (g.connectionRead (d := 152) (by decide))⟩
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 9) (src := 6) (by decide +kernel)
    (outputOpDecode24 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) _ _ (fieldAddr a.b 152) conn3 high 152 rfl rfl ok3 ok3.2.1
  let u4 := storeStep l.actualEntry 1002 u3 (a.physical (fieldAddr a.b 152)) 8
    ((wordAt (bytes a s) (cell .linuxRV a.b 256)).setWidth (8*8))
  have store3 : bytes a u4 = written (bytes a u3) (fieldAddr a.b 152) (wordAt (bytes a s) (cell .linuxRV a.b 256)) :=
    slot_store e ⟨ok3,g.connectionFit (d := 152) (by decide)⟩
  change At (a := a) l u4 1006 at p4
  have path : Path engine .linuxRV a.b (sendTokenLog a.b) s u4 := by
    have log : [observe (address l.actualEntry 994) 994 s,observe (address l.actualEntry 996) 996 u1,
        observe (address l.actualEntry 998) 998 u2,observe (address l.actualEntry 1002) 1002 u3] =
        sendTokenLog a.b := by
      rw [← e.located.entry]
      simp [sendTokenLog,observe,reg2 h.sp,reg2 sp1,connReg conn2,connReg conn3,cell,fieldAddr]
    rw [← log];exact ((r0.path.append r1.path).append r2.path).append r3.path
  have same : bytes a u2 = bytes a s := bytes_mem_congr rfl
  rw [same] at store2
  have keep := (written_record g (d := 144) (by decide) store2).1
  have keep' := (written_record g (d := 152) (by decide) store3).1
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  refine ⟨u4,.block path (sendTokenScope e),⟨p4,sp3.storeKeep,conn3.storeKeep,
    (h.outside.store g (d := 144) (by decide) store2).store g (d := 152) (by decide) store3,
    h.bankKeep e (fun v hv => (keep' v hv).trans (keep v hv))⟩,?_⟩
  apply mem.tokenPair g ok store2
  rw [show tokenBase .linuxRV a.b + 8 = cell .linuxRV a.b 256 by
    unfold tokenBase cell;rw [BitVec.add_assoc];rfl]
  exact store3

end Quic.TPRead.RISCV64
