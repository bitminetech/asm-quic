import Proofs.QuicCertExtsRISCV64Unpack

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization

def readLog (b : Buffers) (j : Site) (base : Nat) (x : Input) (off : Nat) :=
  let suffix := x.extract off x.size
  roundLog b j (base+off) suffix ++ (gateLog b j).map Observation.step ++
    match next x off with
    | none => []
    | some _ => (unpackLog b j).map Observation.step

theorem readBound (b : Buffers) (j : Site) (base : Nat) (x : Input) (off : Nat) :
    cost (readLog b j base x off) ≤ 61 := by
  have bound := roundBound b j (base+off) (x.extract off x.size)
  have gateSize : (gateLog b j).length = 1 := by cases j <;> rfl
  have successSize : (unpackLog b j).length = 5 := by cases j <;> rfl
  unfold readLog
  dsimp only
  rw [cost_append,cost_append,cost_steps,gateSize]
  split
  · rw [show cost [] = 0 from rfl];omega
  · rw [cost_steps,successSize];omega

structure ReadSuccess (a : Invocation) (s t : RAMMachine) (j : Site) (base off n : Nat) (header : Der.Header) : Prop where
  ready : Ready a t (unpackOffset j 5) (base+off) n
  kept : Kept s t
  delta : DerChange .linuxRV a.b (bytes a s) (bytes a t)
  fields : Values t header.tag.toNat (base+header.start) (base+header.stop)

def ReadResult (a : Invocation) (s t : RAMMachine) (j : Site) (base off n : Nat) : Option Der.Header → Prop
  | none => Live a t 562
  | some v => ReadSuccess a s t j base off n v

theorem readNext (e : Loaded load a) (j : Site) {base off n : Nat} {x : Input}
    (w : Window a.b (original a) base x) (ok : off ≤ x.size)
    (c : Ready a s (prepOffset j 0) (base+off) n) (limit : HasWord s (limitReg j) (BitVec.ofNat 64 (base+x.size))) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (readLog a.b j base x off) s t ∧
      ReadResult a s t j base off n (next x off) := by
  have suffix := w.suffix ok
  have len : base+off+(x.extract off x.size).size = base+x.size := by
    rw [ByteArray.size_extract,Nat.min_self];omega
  obtain ⟨u,path,r⟩ := runHeader e j suffix c (by rw [len];exact limit)
  obtain ⟨v,branch,ready,kept,mem⟩ := gate e j r.ready r.status
  have pre : Route engine .linuxRV a.b (children a.callee)
      (roundLog a.b j (base+off) (x.extract off x.size) ++ (gateLog a.b j).map Observation.step) s v :=
    .append path (.block branch (gateScope e j))
  unfold readLog next
  dsimp only
  cases ref : DerNext.reference (x.extract off x.size) with
  | none =>
    have fail : (DerNext.outcome (x.extract off x.size)).1 ≠ 0 := by rw [DerNext.outcome,ref];decide
    rw [if_pos fail] at ready
    refine ⟨v,?_,ready.active⟩
    change Route _ _ _ _ (_ ++ []) _ _
    rw [List.append_nil];exact pre
  | some z =>
    have good : (DerNext.outcome (x.extract off x.size)).1 = 0 := by rw [DerNext.outcome,ref]
    rw [good,if_neg (show ¬ (0 : Address) ≠ 0 from fun h => h rfl)] at ready
    have actual : Parsed .linuxRV a.b (bytes a v) z := by
      rw [mem];exact r.fields z ref
    obtain ⟨t,loads,after,values,held,eq⟩ := unpack e j ready actual
    refine ⟨t,.append pre (.block loads (unpackScope e j)),after,(r.kept.chain kept).chain held,?_,?_⟩
    · rw [eq,mem];exact r.delta
    · change Values t z.tag.toNat (base+(off+z.start)) (base+(off+z.stop))
      rw [←Nat.add_assoc,←Nat.add_assoc];exact values

theorem rejectRun (e : Loaded load a) (h : Live a s 562) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      ((rejectLog a.b).map Observation.step) s t ∧ Answer a t reject := by
  obtain ⟨t,path,ans⟩ := rejectPath e h
  exact ⟨t,.block path (rejectScope e),ans⟩

end Quic.CertExts.RISCV64
