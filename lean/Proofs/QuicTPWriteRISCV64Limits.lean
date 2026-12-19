import Proofs.QuicTPWriteLimitBytes
import Proofs.QuicTPWriteRISCV64PickLimits

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def LimitTrace (a : Invocation) (x : Input) (es : List (Observation CallLog)) : Prop :=
  ∃ e0 e1 e2 e3 e4 e5,
    IntegerTrace a 0 1 x.idle 0 e0 ∧
    IntegerTrace a 1 3 1452 (fields1 x).length e1 ∧
    IntegerTrace a 2 4 x.maxData (fields2 x).length e2 ∧
    IntegerTrace a 3 5 x.streamData (fields3 x).length e3 ∧
    IntegerTrace a 4 6 x.streamData (fields4 x).length e4 ∧
    IntegerTrace a 5 8 x.maxStreams (fields5 x).length e5 ∧
    es = ((selectLog0 a.b).map Observation.step ++ e0) ++
        ((selectLog1 a.b).map Observation.step ++ e1) ++
        ((selectLog2 a.b).map Observation.step ++ e2) ++
        ((selectLog3 a.b).map Observation.step ++ e3) ++
        ((selectLog4 a.b).map Observation.step ++ e4) ++
        ((selectLog5 a.b).map Observation.step ++ e5)

variable {es fs : List (Observation CallLog)}

theorem LimitTrace.public (e : Loaded l a) {b : Invocation} {l' : Load .linuxRV}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : LimitTrace a x es) (d : LimitTrace b x fs) : es = fs := by
  obtain ⟨ps0,ps1,ps2,ps3,ps4,ps5,p0,p1,p2,p3,p4,p5,rfl⟩ := h
  obtain ⟨qs0,qs1,qs2,qs3,qs4,qs5,q0,q1,q2,q3,q4,q5,rfl⟩ := d
  rw [same,p0.public e f same q0,
    p1.public e f same q1,
    p2.public e f same q2,
    p3.public e f same q3,
    p4.public e f same q4,
    p5.public e f same q5]

theorem LimitTrace.limit (h : LimitTrace a x es) : cost charge es ≤ 4254 := by
  obtain ⟨ps0,ps1,ps2,ps3,ps4,ps5,p0,p1,p2,p3,p4,p5,rfl⟩ := h
  have len := limitsBound x
  simp only [limits,List.length_append] at len
  simp only [costAppend,costSteps]
  have b0 := p0.limit
  have l0 : (selectLog0 a.b).length = 2 := rfl
  have b1 := p1.limit
  have l1 : (selectLog1 a.b).length = 2 := rfl
  have b2 := p2.limit
  have l2 : (selectLog2 a.b).length = 2 := rfl
  have b3 := p3.limit
  have l3 : (selectLog3 a.b).length = 2 := rfl
  have b4 := p4.limit
  have l4 : (selectLog4 a.b).length = 2 := rfl
  have b5 := p5.limit
  have l5 : (selectLog5 a.b).length = 2 := rfl
  omega

theorem Cursor.limitsRun {m₀ : Bytes} (h : Cursor l a m [] 36 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) :
    ∃ t es, Route engine .linuxRV a.b (children a) es s t ∧ LimitTrace a x es ∧
      Cursor l a m (limits x) 338 t := by
  have len := limitsBound x
  simp only [limits,List.length_append] at len
  obtain ⟨s0,es0,r0,t0,c0⟩ := h.select0 e input initial z (by
    simp only [List.length_nil];omega)
  rw [List.nil_append] at c0
  obtain ⟨s1,es1,r1,t1,c1⟩ := c0.select1 e z (by
    omega)
  obtain ⟨s2,es2,r2,t2,c2⟩ := c1.select2 e input initial z (by
    simp only [List.length_append] <;> omega)
  obtain ⟨s3,es3,r3,t3,c3⟩ := c2.select3 e input initial z (by
    simp only [List.length_append] <;> omega)
  obtain ⟨s4,es4,r4,t4,c4⟩ := c3.select4 e input initial z (by
    simp only [List.length_append] <;> omega)
  obtain ⟨s5,es5,r5,t5,c5⟩ := c4.select5 e input initial z (by
    simp only [List.length_append] <;> omega)
  have path := ((((r0.append r1).append r2).append r3).append r4).append r5
  exact ⟨_,_,path,⟨es0,es1,es2,es3,es4,es5,t0,t1,t2,t3,t4,t5,rfl⟩,c5⟩

end Quic.TPWrite.RISCV64
