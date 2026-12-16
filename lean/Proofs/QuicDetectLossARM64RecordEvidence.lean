import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordChild
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

def recordKey (a : Invocation os) : RecordAt.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .record,connection a,p.work os.profile,p.lookupOut os.profile,p.childSP os.profile,linkPC p .record⟩

def recordTrace (a : Invocation os) := RecordAt.Registered.trace os.profile (recordKey a)

structure RecordEvidence (a : Invocation os) (s t : State) (item : Expected.Slot) : Prop where
  pc : t.pc = linkPC (buffers a) .record
  sp : t.sp = s.sp
  live : t.status = .Running
  keeps : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 →
    t.regs.read i = s.regs.read i
  ambient : RecordAt.ARM64.ambient t = RecordAt.ARM64.ambient s
  mem : t.mem = s.mem.write64 ((buffers a).lookupOut os.profile) (BitVec.ofNat 64 item.offset)

theorem RecordRun.evidence (run : RecordRun (d.load .record) s es t) (e : Loaded l a)
    (h : RecordStart a s i) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordEvidence a s t item ∧ es = recordTrace a ∧ es.length ≤ 12 ∧
      RecordAt.Registered.Footprint os.profile (recordKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  have result := (h.lookup e valid atSlot).word
  let m := RecordAt.ARM64.registered (recordOS os)
  let f := recordLoad (d.load .record)
  have proof := record_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = recordKey a := by
    have sp : s.sp = p.childSP os.profile := by rw [child_sp];exact h.sp
    have ret : f.actualCall + 4 = linkPC p .record :=
      (record_link _).trans (continuation_eq bound .record)
    have dest : f.actualEntry = childEntry p .record :=
      (record_entry _).trans (destination bound .record)
    unfold recordKey
    change RecordAt.Registered.Public.mk f.actualEntry (reg s 0) (reg s 1) (reg s 2) s.sp (f.actualCall + 4) = _
    rw [dest,sp,ret,h.conn,h.input_ptr,h.output_ptr]
  have host : (recordOS os).profile = os.profile := by cases os <;> rfl
  have events : es = recordTrace a := by
    unfold recordTrace
    rw [← publicKey,← host]
    exact trace
  refine ⟨⟨abi.1.trans ((record_link _).trans (continuation_eq bound .record)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,events,?_,?_⟩
  · change t.mem = s.mem.write64 (reg s 2) (RecordAt.ARM64.inputWords s).word at mem
    rw [h.output_ptr,result] at mem
    exact mem
  · rw [events];cases os <;> exact Nat.le_refl _
  · rw [← publicKey,← host];exact footprint

end Quic.DetectLoss.Machine.ARM64
