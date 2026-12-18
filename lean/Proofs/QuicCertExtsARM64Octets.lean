import Proofs.QuicCertExtsARM64Payload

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

variable {d : Target} {i tag first last : Nat} {critical : Bool}

variable {base p : Nat} {x : Input}

def valueLog (b : Buffers) (os : OS) (base : Nat) (x : Input) (p : Nat) :=
  let pre := readLog b os .octets base x p
  match next x p with
  | none => pre
  | some h => pre ++ (payloadLog b h).map Observation.step

theorem valueBound (b : Buffers) (os : OS) (base : Nat) (x : Input) (p : Nat) :
    cost (valueLog b os base x p) ≤ 65 := by
  have pre := readBound b os .octets base x p
  unfold valueLog
  dsimp only
  split
  · omega
  · next h _ =>
      have := payloadBound b h
      rw [cost_append,cost_steps];omega

theorem valueRead (e : Loaded load a) (o : Der.Value)
    (c : Pending a s (prepOffset .octets 0) d (base+p) true)
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop)
    (small : x.size ≤ 2048) (fit : p ≤ x.size) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (valueLog a.b os base x p) s t ∧
      Decoded a s t d (dataField o true x p) := by
  obtain ⟨u,path,change,result⟩ := fieldRead e .octets (.inr rfl) c w stop fit
  unfold valueLog dataField
  dsimp only
  cases pick : next x p with
  | none =>
    rw [pick] at result
    exact ⟨u,path,result⟩
  | some h =>
    rw [pick,FieldResult] at result
    obtain ⟨t,run,scope,answer⟩ := payload e result.1 result.2 w stop small pick o
    exact ⟨t,path.append (.block run scope),answer.before (change h pick)⟩

def explicitLog (b : Buffers) (os : OS) (base : Nat) (x : Input) (h : Der.Header) :=
  let test := (booleanLog b (base+h.start) (h.value x).content).map Observation.step
  if criticalOK (h.value x) then test ++ valueLog b os base x h.stop else test

theorem explicitBound (b : Buffers) (os : OS) (base : Nat) (x : Input) (h : Der.Header) :
    cost (explicitLog b os base x h) ≤ 73 := by
  have pre := booleanBound b (base+h.start) (h.value x).content
  have last := valueBound b os base x h.stop
  unfold explicitLog
  dsimp only
  split
  · rw [cost_append,cost_steps];omega
  · rw [cost_steps];omega

theorem explicitRead (e : Loaded load a) (o : Der.Value) {h : Der.Header}
    (c : Pending a s 448 d i false)
    (fields : Values s h.tag.toNat (base+h.start) (base+h.stop))
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop)
    (small : x.size ≤ 2048) (pick : next x p = some h) (tag1 : h.tag = 1) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (explicitLog a.b os base x h) s t ∧
      Decoded a s t d (if criticalOK (h.value x) then dataField o true x h.stop else none) := by
  obtain ⟨_,_,lo,hi⟩ := next_bounds small pick
  have sz := (sizes small pick).2
  have endAt : base+h.start+(h.value x).content.size = base+h.stop := by omega
  obtain ⟨u,run,scope,change,result⟩ := boolean e (f := h.value x) (w.value small pick)
    (by omega) tag1 c (by rw [endAt];exact fields)
  unfold explicitLog
  dsimp only
  by_cases good : criticalOK (h.value x)
  · rw [if_pos good,if_pos good]
    rw [if_pos good,endAt] at result
    obtain ⟨t,path,outcome⟩ := valueRead e o result w stop small hi
    exact ⟨t,.append (.block run scope) path,outcome.before change⟩
  · rw [if_neg good,if_neg good]
    rw [if_neg good] at result
    exact ⟨u,.block run scope,result⟩

end Quic.CertExts.ARM64
