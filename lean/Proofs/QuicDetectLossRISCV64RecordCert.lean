import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordCode
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

open Quic.RISCV64.WordRAM

def recordCall (a : Invocation) (s : RAMMachine) : RecordAt.RISCV64.CallState :=
  let p := buffers a
  let w := recordWords a s
  ⟨s,childEntry p .record,connection a,p.work .linuxRV,p.lookupOut .linuxRV,w.ringBase,w.head,
    w.capacity,w.index,a.physical (p.lookupOut .linuxRV),linkPC p .record⟩

theorem RecordStart.call_eq (h : RecordStart a s i) (e : Loaded l a) (d : Children l) :
    recordCall a s = lookupCall a (d.load .record) s := by
  have conn : reg s .x10 = connection a := by
    have eq : s.regs.get? .x10 = some (connection a) := h.conn
    simp only [reg,eq,Option.getD_some]
  dsimp only [recordCall,lookupCall]
  rw [destination (bound_calls e d),continuation_eq (bound_calls e d),conn,work_base]
  rfl

theorem RecordStart.arg_align (h : RecordStart a s i) (e : Loaded l a) :
    (recordCall a s).output.toNat % 8 = 0 := e.geometry.lookup_align e.stackAligned

theorem RecordStart.outputScope (h : RecordStart a s i) (e : Loaded l a) :
    canWrite (buffers a) ((buffers a).lookupOut .linuxRV) 8 :=
  ⟨by decide,h.arg_align e,Or.inr e.geometry.lookup_area⟩

theorem RecordStart.writeGrant (h : RecordStart a s i) (e : Loaded l a) :
    OrdinaryWordWrite s (recordCall a s).output (recordCall a s).physical := by
  have g := e.stores _ h.fixed _ _ (h.outputScope e)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨status,st,priv⟩,(e.live _ h.fixed).1,mode,tr⟩

theorem RecordStart.outputSeparate (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    ∀ i < 8, ¬ z.footprint ((recordCall a s).physical + BitVec.ofNat 64 i).toNat := by
  intro i hi
  change ¬ z.footprint (a.physical ((buffers a).lookupOut .linuxRV) + BitVec.ofNat 64 i).toNat
  rw [← e.writeLinear _ _ (h.outputScope e) _ hi]
  exact z.reserve _ hi

theorem record_fetch_room {i : Nat} (member : i ∈ RecordAt.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 44 :=
  (by decide +kernel : ∀ j ∈ RecordAt.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 44) i member

theorem record_fetch_scope (e : Loaded l a) (z : RecordEnv a d)
    {i : Nat} (member : i ∈ RecordAt.RISCV64.offsets) :
    let v := childEntry (buffers a) .record + BitVec.ofNat 64 i
    let scope := recordScope (buffers a) (d.load .record)
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  rw [← destination (bound_calls e d)]
  have fit := (record_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.valid fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.valid (d := i) (by change i+2 ≤ 44; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.valid (by change i+2+2 ≤ 44;omega) (by decide)


theorem record_load_area (e : Loaded l a) (v : Address) (off : v = 2208 ∨ v = 2200 ∨ v = 2192) :
    (connection a+v).toNat % 8 = 0 ∧ inside (buffers a).ram (connection a+v) 8 := by
  rcases off with rfl|rfl|rfl
  · have field := a.input.connField 2208 (by decide) (by decide)
    exact ⟨field.aligned e.geometry,field.area e.geometry⟩
  · have field := a.input.connField 2200 (by decide) (by decide)
    exact ⟨field.aligned e.geometry,field.area e.geometry⟩
  · have field := a.input.connField 2192 (by decide) (by decide)
    exact ⟨field.aligned e.geometry,field.area e.geometry⟩

end Quic.DetectLoss.Machine.RISCV64
