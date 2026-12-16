import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordChild
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

def recordKey (a : Invocation os) : RecordAt.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .record,connection a,p.work os.profile,p.lookupOut os.profile,p.childSP os.profile,linkPC p .record⟩

def recordTrace (a : Invocation os) := RecordAt.Registered.trace os.profile (recordKey a)

structure RecordEvidence (a : Invocation os) (s t : Cpu) (item : Expected.Slot) : Prop where
  pc : t.rip = linkPC (buffers a) .record
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  keeps : RecordAt.X86_64.nonvolatile t = RecordAt.X86_64.nonvolatile s
  ambient : RecordAt.X86_64.ambient t = RecordAt.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q ((buffers a).lookupOut os.profile) (BitVec.ofNat 64 item.offset)

theorem RecordRun.evidence (run : RecordRun (d.load .record) s es t) (e : Loaded l a)
    (h : RecordStart a s i) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordEvidence a s t item ∧ es = recordTrace a ∧ es.length ≤ 10 ∧
      RecordAt.Registered.Footprint os.profile (recordKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  have result := (h.lookup e valid atSlot).word
  let m := RecordAt.X86_64.registered (recordOS os)
  let f := recordLoad (d.load .record)
  have proof := record_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = recordKey a := by
    have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp];exact h.sp
    have ret : f.actualCall + 5 = linkPC p .record :=
      (record_link _).trans (continuation_eq bound .record)
    have dest : f.actualEntry = childEntry p .record :=
      (record_entry _).trans (destination bound .record)
    unfold recordKey
    change RecordAt.Registered.Public.mk f.actualEntry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp (f.actualCall + 5) = _
    rw [dest,sp,ret,h.conn,h.input_ptr,h.output_ptr]
  have host : (recordOS os).profile = os.profile := by cases os <;> rfl
  have events : es = recordTrace a := by
    unfold recordTrace
    rw [← publicKey,← host]
    exact trace
  refine ⟨⟨abi.1.trans ((record_link _).trans (continuation_eq bound .record)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,events,?_,?_⟩
  · change t.mem = s.mem.writeSize .q s.regs.rdx (RecordAt.X86_64.inputWords s).word at mem
    rw [h.output_ptr,result] at mem
    exact mem
  · rw [events];cases os <;> exact Nat.le_refl _
  · rw [← publicKey,← host];exact footprint

end Quic.DetectLoss.Machine.X86_64
