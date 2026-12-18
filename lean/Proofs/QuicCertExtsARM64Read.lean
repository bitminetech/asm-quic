import Proofs.QuicCertExtsARM64Unpack

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open EthLib.Serialization

def readLog (b : Buffers) (os : OS) (j : Site) (base : Nat) (x : Input) (off : Nat) :=
  let suffix := x.extract off x.size
  roundLog b os j (base+off) suffix ++ (gateLog b j).map Observation.step ++
    match next x off with
    | none => []
    | some _ => (unpackLog b os j).map Observation.step

theorem readBound (b : Buffers) (os : OS) (j : Site) (base : Nat) (x : Input) (off : Nat) :
    cost (readLog b os j base x off) ≤ 61 := by
  have bound := roundBound b os j (base+off) (x.extract off x.size)
  have gateSize : (gateLog b j).length = 1 := by cases j <;> rfl
  have successSize : (unpackLog b os j).length = 4 := by cases j <;> rfl
  unfold readLog
  dsimp only
  rw [cost_append,cost_append,cost_steps,gateSize]
  split
  · rw [show cost [] = 0 from rfl];omega
  · rw [cost_steps,successSize];omega

structure ReadSuccess (a : Invocation os) (s t : State) (j : Site) (base off n : Nat) (header : Der.Header) : Prop where
  ready : Ready a t (unpackOffset j 4) (base+off) n
  kept : Kept s t
  delta : DerChange os.profile a.b (bytes s.mem) (bytes t.mem)
  fields : Values t header.tag.toNat (base+header.start) (base+header.stop)

def ReadResult (a : Invocation os) (s t : State) (j : Site) (base off n : Nat) : Option Der.Header → Prop
  | none => Live a t 728
  | some v => ReadSuccess a s t j base off n v

theorem readNext (e : Loaded load a) (j : Site) {base off n : Nat} {x : Input}
    (w : Window a.b (original a) base x) (ok : off ≤ x.size)
    (c : Ready a s (prepOffset j 0) (base+off) n) (limit : reg s (limitReg j) = BitVec.ofNat 64 (base+x.size)) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (readLog a.b os j base x off) s t ∧
      ReadResult a s t j base off n (next x off) := by
  have suffix := w.suffix ok
  have len : base+off+(x.extract off x.size).size = base+x.size := by
    rw [ByteArray.size_extract,Nat.min_self];omega
  obtain ⟨u,path,r⟩ := runHeader e j suffix c (by rw [len];exact limit)
  obtain ⟨v,branch,ready,kept,mem⟩ := gate e j r.ready r.status
  have pre : Route engine os.profile a.b (children os a.callee)
      (roundLog a.b os j (base+off) (x.extract off x.size) ++ (gateLog a.b j).map Observation.step) s v :=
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
    have actual : Parsed os.profile a.b (bytes v.mem) z := by
      rw [mem];exact r.fields z ref
    obtain ⟨t,loads,after,values,held,eq⟩ := unpack e j ready actual
    refine ⟨t,.append pre (.block loads (unpackScope e j)),after,(r.kept.chain kept).chain held,?_,?_⟩
    · rw [eq,mem];exact r.delta
    · change Values t z.tag.toNat (base+(off+z.start)) (base+(off+z.stop))
      rw [←Nat.add_assoc,←Nat.add_assoc];exact values

theorem rejectRun (e : Loaded load a) (h : Live a s 728) :
    ∃ t, Route engine os.profile a.b (children os a.callee)
      ((rejectLog a.b).map Observation.step) s t ∧ Answer a t reject := by
  obtain ⟨t,path,ans⟩ := rejectPath e h
  exact ⟨t,.block path (rejectScope e),ans⟩

end Quic.CertExts.ARM64
