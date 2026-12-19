import Proofs.QuicTPReadRISCV64StoreSites
import Proofs.QuicTPReadLimitSlot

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

def writeSite : LimitSlot → Nat
  | .idle => 402
  | .udp => 420
  | .maxData => 430
  | .localStream => 440
  | .remoteStream => 450
  | .streams => 468
  | .exponent => 500
  | .delay => 524
  | .cidLimit => 540

def jumpSite : LimitSlot → Nat
  | .idle => 404
  | .udp => 422
  | .maxData => 432
  | .localStream => 442
  | .remoteStream => 452
  | .streams => 470
  | .exponent => 502
  | .delay => 526
  | .cidLimit => 542

def jumpDistance : LimitSlot → Nat
  | .idle => 468
  | .udp => 450
  | .maxData => 440
  | .localStream => 430
  | .remoteStream => 420
  | .streams => 402
  | .exponent => 370
  | .delay => 346
  | .cidLimit => 330

def writeLog (j : LimitSlot) (b : Buffers) : List Event :=
  [⟨address b.entry (writeSite j),fetchWidth (address b.entry (writeSite j)) (writeSite j),
    [(.write,cell .linuxRV b (j.offset .linuxRV),8)]⟩,
   ⟨address b.entry (jumpSite j),fetchWidth (address b.entry (jumpSite j)) (jumpSite j),[]⟩]

theorem writeScope (j : LimitSlot) (e : Loaded l a) : Scoped .linuxRV a.b (writeLog j a.b) := by
  have ok : writes .linuxRV a.b (cell .linuxRV a.b (j.offset .linuxRV)) 8 :=
    .inr (e.geometry.frameWord (j.fit _) (by decide))
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine .cons (e.geometry.observed (d := writeSite j)
    (by change writeSite j + _ ≤ 1088;have := (fw (writeSite j)).2
        have : writeSite j ≤ 540 := by cases j <;> decide
        omega) (fw _).1
    (singleAccess (x := (.write,cell .linuxRV a.b (j.offset .linuxRV),8)) ok)) ?_
  exact .cons (e.geometry.observed (d := jumpSite j)
    (by change jumpSite j + _ ≤ 1088;have := (fw (jumpSite j)).2
        have : jumpSite j ≤ 542 := by cases j <;> decide
        omega) (fw _).1 noAccess) .empty

theorem storeLimit (j : LimitSlot) {value : Nat} (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (writeSite j) cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 value)) (fit : value < 2^64) :
    ∃ t, Route engine .linuxRV a.b c ((writeLog j a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire {q with limits := j.put q.limits value} ∧
      HasWord t 24 last := by
  have g := e.geometry
  have stage : stageOffset .linuxRV = 176 := by rfl
  have dec : (decodeAt (writeSite j)).run s =
      .ok (.C_SDSP (BitVec.ofNat 6 (j.offset .linuxRV / 8),.Regidx 11)) s := by
    have enabled := (e.controls _ h.pc.frame).2.1
    cases j with
    | idle => exact writeOpDecode0 s enabled
    | udp => exact writeOpDecode2 s enabled
    | maxData => exact writeOpDecode4 s enabled
    | localStream => exact writeOpDecode6 s enabled
    | remoteStream => exact writeOpDecode8 s enabled
    | streams => exact writeOpDecode10 s enabled
    | exponent => exact writeOpDecode12 s enabled
    | delay => exact writeOpDecode14 s enabled
    | cidLimit => exact writeOpDecode16 s enabled
  have slot := wordSlot (a := a) g (j.fit .linuxRV) (j.align .linuxRV)
  obtain ⟨r0,p1⟩ := one_store8 e h.pc (base := 2) (src := 11) (by cases j <;> decide +kernel)
    dec (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b (j.offset .linuxRV)) h.sp val (BitVec.ofNat 12 (j.offset .linuxRV))
    (by cases j <;> rfl) (by cases j <;> rfl) slot.1 slot.1.2.1
  rw [show writeSite j + instructionWidth (writeSite j) = jumpSite j by cases j <;> rfl] at p1
  let u := storeStep l.actualEntry (writeSite j) s (a.physical (cell .linuxRV a.b (j.offset .linuxRV)))
    8 ((BitVec.ofNat 64 value).setWidth (8*8))
  have store : bytes a u = written (bytes a s) (cell .linuxRV a.b (j.offset .linuxRV))
      (BitVec.ofNat 64 value) := slot_store e slot
  obtain ⟨mem,_⟩ := h.mem.writeLimit g j fit
    (by intro i hi;simp [saved] at hi;rw [stage];omega) store
  have dec' : (decodeAt (jumpSite j)).run u =
      .ok (.C_J (BitVec.ofNat 11 (jumpDistance j / 2))) u := by
    have enabled := (e.controls _ p1.frame).2.1
    cases j with
    | idle => exact writeOpDecode1 u enabled
    | udp => exact writeOpDecode3 u enabled
    | maxData => exact writeOpDecode5 u enabled
    | localStream => exact writeOpDecode7 u enabled
    | remoteStream => exact writeOpDecode9 u enabled
    | streams => exact writeOpDecode11 u enabled
    | exponent => exact writeOpDecode13 u enabled
    | delay => exact writeOpDecode15 u enabled
    | cidLimit => exact writeOpDecode17 u enabled
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 872) (by cases j <;> decide +kernel)
    dec' (BitVec.ofNat 21 (jumpDistance j)) (by cases j <;> rfl)
    (by unfold address;rw [BitVec.add_assoc];cases j <;> rfl) (by decide)
  have log : [observe (address l.actualEntry (writeSite j)) (writeSite j) s,
      observe (address l.actualEntry (jumpSite j)) (jumpSite j) u] = writeLog j a.b := by
    rw [← e.located.entry]
    have sp := reg2 h.sp
    cases j <;> simp [observe,writeLog,writeSite,jumpSite,cell,LimitSlot.offset,LimitSlot.displacement,stage,sp]
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  exact ⟨_,.block path (writeScope j e),⟨p2,h.sp.storeKeep.jump,h.conn.storeKeep.jump,
    h.cursor.storeKeep.jump,h.stop.storeKeep.jump,h.seen.storeKeep.jump,mem⟩,next.storeKeep.jump⟩

end Quic.TPRead.RISCV64
