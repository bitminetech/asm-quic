import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64Fields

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFrame.Registered (Placed)

def encodedPC : Control → Nat
  | .reset => fieldEnd .resetFinal
  | .stop => fieldEnd .stopCode
  | .credit => fieldEnd .creditValue

noncomputable def controlBytesLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) : Control → List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α)))
  | .reset => (tagLog b n .reset).map Observation.step ++
      encodeLog α b calls (n+1) .resetID ++
      encodeLog α b calls (n+1+(Field.resetID.encoded b.q).length) .resetCode ++
      encodeLog α b calls (n+1+(Field.resetID.encoded b.q).length+(Field.resetCode.encoded b.q).length) .resetFinal
  | .stop => (tagLog b n .stop).map Observation.step ++
      encodeLog α b calls (n+1) .stopID ++
      encodeLog α b calls (n+1+(Field.stopID.encoded b.q).length) .stopCode
  | .credit => (tagLog b n .credit).map Observation.step ++
      encodeLog α b calls (n+1) .creditID ++
      encodeLog α b calls (n+1+(Field.creditID.encoded b.q).length) .creditValue

theorem controlBytesCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) (c : Control) :
    cost (gateCharge (varintCharge charge)) (controlBytesLog α b calls n c) ≤ 357 := by
  cases c
  · have tagSize : (tagLog b n .reset).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .resetID
    have := encodeCost charge b calls (n+1+(Field.resetID.encoded b.q).length) .resetCode
    have := encodeCost charge b calls (n+1+(Field.resetID.encoded b.q).length+(Field.resetCode.encoded b.q).length) .resetFinal
    rw [controlBytesLog,costAppend,costAppend,costAppend,costSteps]
    omega
  · have tagSize : (tagLog b n .stop).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .stopID
    have := encodeCost charge b calls (n+1+(Field.stopID.encoded b.q).length) .stopCode
    rw [controlBytesLog,costAppend,costAppend,costSteps]
    omega
  · have tagSize : (tagLog b n .credit).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .creditID
    have := encodeCost charge b calls (n+1+(Field.creditID.encoded b.q).length) .creditValue
    rw [controlBytesLog,costAppend,costAppend,costSteps]
    omega

theorem controlBytes (e : Loaded l a) (z : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (c : Control) (h : Active l a s (emitAt c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : ControlData a.b m) (fit : n + c.reserve ≤ a.b.q.room) :
    ∃ t m', Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
        (controlBytesLog rest.Log a.b a.calls n c) s t ∧
      Active l a t (encodedPC c) (n + (c.encode a.b.q).length) ∧
      Placed m m' (a.b.atByte n) (c.encode a.b.q) ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) := by
  have g := e.geometry
  have room : n < a.b.q.room := by cases c <;> simp only [Control.reserve] at fit <;> omega
  obtain ⟨t0,m0,step,h0,p0,b0,scope⟩ := writeTag e c h bank room
  have r0 : Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
      ((tagLog a.b n c).map Observation.step) s t0 := .block step scope
  have d0 := data.output g (by exact room) p0
  cases c
  · simp only [Control.reserve] at fit
    have := Field.resetID.small a.b.q
    have fit1 : n+1+(Field.resetID.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t1,m1,r1,h1,p1,b1⟩ :=
      encodeField e z ring rest .resetID h0 b0 d0 fit1
    have part1 : Placed m m1 (a.b.atByte n) ([tag .reset] ++ Field.resetID.encoded a.b.q) := by
      apply placedAppend g p0
      · exact p1
      · simp only [List.length_singleton,← Nat.add_assoc];exact fit1
    have d1 := d0.output g fit1 p1
    have := Field.resetCode.small a.b.q
    have fit2 : n+1+(Field.resetID.encoded a.b.q).length+(Field.resetCode.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t2,m2,r2,h2,p2,b2⟩ :=
      encodeField e z ring rest .resetCode h1 b1 d1 fit2
    have part2 : Placed m m2 (a.b.atByte n) ([tag .reset] ++ Field.resetID.encoded a.b.q ++ Field.resetCode.encoded a.b.q) := by
      apply placedAppend g part1
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact p2
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact fit2
    have d2 := d1.output g fit2 p2
    have := Field.resetFinal.small a.b.q
    have fit3 : n+1+(Field.resetID.encoded a.b.q).length+(Field.resetCode.encoded a.b.q).length+(Field.resetFinal.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t3,m3,r3,h3,p3,b3⟩ :=
      encodeField e z ring rest .resetFinal h2 b2 d2 fit3
    have part3 : Placed m m3 (a.b.atByte n) ([tag .reset] ++ Field.resetID.encoded a.b.q ++ Field.resetCode.encoded a.b.q ++ Field.resetFinal.encoded a.b.q) := by
      apply placedAppend g part2
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact p3
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact fit3
    refine ⟨t3,m3,((r0.append r1).append r2).append r3,?_,part3,b3⟩
    change Active l a t3 _ (n + ([tag .reset] ++ Field.resetID.encoded a.b.q ++ Field.resetCode.encoded a.b.q ++ Field.resetFinal.encoded a.b.q).length)
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact h3
  · simp only [Control.reserve] at fit
    have := Field.stopID.small a.b.q
    have fit1 : n+1+(Field.stopID.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t1,m1,r1,h1,p1,b1⟩ :=
      encodeField e z ring rest .stopID h0 b0 d0 fit1
    have part1 : Placed m m1 (a.b.atByte n) ([tag .stop] ++ Field.stopID.encoded a.b.q) := by
      apply placedAppend g p0
      · exact p1
      · simp only [List.length_singleton,← Nat.add_assoc];exact fit1
    have d1 := d0.output g fit1 p1
    have := Field.stopCode.small a.b.q
    have fit2 : n+1+(Field.stopID.encoded a.b.q).length+(Field.stopCode.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t2,m2,r2,h2,p2,b2⟩ :=
      encodeField e z ring rest .stopCode h1 b1 d1 fit2
    have part2 : Placed m m2 (a.b.atByte n) ([tag .stop] ++ Field.stopID.encoded a.b.q ++ Field.stopCode.encoded a.b.q) := by
      apply placedAppend g part1
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact p2
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact fit2
    refine ⟨t2,m2,(r0.append r1).append r2,?_,part2,b2⟩
    change Active l a t2 _ (n + ([tag .stop] ++ Field.stopID.encoded a.b.q ++ Field.stopCode.encoded a.b.q).length)
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact h2
  · simp only [Control.reserve] at fit
    have := Field.creditID.small a.b.q
    have fit1 : n+1+(Field.creditID.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t1,m1,r1,h1,p1,b1⟩ :=
      encodeField e z ring rest .creditID h0 b0 d0 fit1
    have part1 : Placed m m1 (a.b.atByte n) ([tag .credit] ++ Field.creditID.encoded a.b.q) := by
      apply placedAppend g p0
      · exact p1
      · simp only [List.length_singleton,← Nat.add_assoc];exact fit1
    have d1 := d0.output g fit1 p1
    have := Field.creditValue.small a.b.q
    have fit2 : n+1+(Field.creditID.encoded a.b.q).length+(Field.creditValue.encoded a.b.q).length ≤ a.b.q.room := by omega
    obtain ⟨t2,m2,r2,h2,p2,b2⟩ :=
      encodeField e z ring rest .creditValue h1 b1 d1 fit2
    have part2 : Placed m m2 (a.b.atByte n) ([tag .credit] ++ Field.creditID.encoded a.b.q ++ Field.creditValue.encoded a.b.q) := by
      apply placedAppend g part1
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact p2
      · simp only [List.length_append,List.length_singleton,← Nat.add_assoc];exact fit2
    refine ⟨t2,m2,(r0.append r1).append r2,?_,part2,b2⟩
    change Active l a t2 _ (n + ([tag .credit] ++ Field.creditID.encoded a.b.q ++ Field.creditValue.encoded a.b.q).length)
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact h2

end Quic.StreamOut.RISCV64
